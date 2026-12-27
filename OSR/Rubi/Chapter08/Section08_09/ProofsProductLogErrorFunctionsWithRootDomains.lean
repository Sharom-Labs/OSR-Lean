module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.PowerSubstitution
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_09.LemmasProductLogPositivityAndOpenMap
import OSR.Rubi.Chapter08.Section08_09.ProofsRules001To027ByReduction
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Product logarithm primitives with error functions and explicit root domains -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W Ei GE GEi : 𝕜 → 𝕜} {D DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- Require the order balance and the domain of the root in the written divisor. -/
def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions : CalculusRule := { rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:24"
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .eq (.var "p") (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1))))),
    .ne (.app2 .root (.app2 .mul (.var "c") (.var "n")) (.int 2)) (.int 0)] }

noncomputable def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads : List HeadSemantics := rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads

theorem rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (R :
    InverseAndHalfIntegerPowerLaws I P) (pm : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hEi : ErfiHeadHasItsMeaning I GEi) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.conditions rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.body rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.result := by
  intro env hcs t hF
  simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hEi.head, hEi.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : 𝕜) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * n := ⟨_, rfl⟩
  have hq3 : I.rootDefined κ 2 := by rw [hκe]; exact ‹I.rootDefined (c * n) 2›
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact ‹¬I.root (c * n) 2 = 0›
  have hn0 : n ≠ 0 := by
    intro h
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hq3).trans (by rw [hκe, h]; simp)))
  have hnk : n * k = -1 := by
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : I.pi * c * n = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := pm _ hq3
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : 𝕜) := K.int_defined _ _ hc
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      rw [mul_inv, hk]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

theorem rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
        (InverseAndHalfIntegerPowerLaws.real E) (Section08_09.root_pi_mul_real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfiHeadHasItsMeaning.real (by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp
          [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

theorem rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
        (TrigAndExpLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E) (Section08_09.root_pi_mul_complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
          [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.withConstantsOffCut with id := "integration.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads

theorem rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads] <;> decide) rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts

/-- Require the order balance and the domain of the root in the written divisor. -/
def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions : CalculusRule := { rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:25"
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .eq (.var "p") (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1))))),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "n")) (.int 2)) (.int 0)] }

noncomputable def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads : List HeadSemantics := rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads

theorem rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (R :
    InverseAndHalfIntegerPowerLaws I P) (pm : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hE : ErfHeadHasItsMeaning I GE) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.conditions rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.body rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.result := by
  intro env hcs t hF
  simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : 𝕜) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * n) := ⟨_, rfl⟩
  have hq3 : I.rootDefined κ 2 := by rw [hκe]; exact ‹I.rootDefined (-(c * n)) 2›
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact ‹¬I.root (-(c * n)) 2 = 0›
  have hn0 : n ≠ 0 := by
    intro h
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hq3).trans (by rw [hκe, h]; simp)))
  have hnk : n * k = -1 := by
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : -(I.pi * c * n) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := pm _ hq3
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hE.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : 𝕜) := K.int_defined _ _ hc
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      rw [inv_neg, mul_inv, hk]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

theorem rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
        (InverseAndHalfIntegerPowerLaws.real E) (Section08_09.root_pi_mul_real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp
          [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

theorem rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
        (TrigAndExpLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E) (Section08_09.root_pi_mul_complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
          [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.withConstantsOffCut with id := "integration.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads

theorem rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads] <;> decide) rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts

/-- Require the order balance and the domain of the root in the written divisor. -/
def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions : CalculusRule := { rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:38"
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (-1)),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "n") (.int 0)] }

noncomputable def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads : List HeadSemantics := rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads

theorem rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (R :
    InverseAndHalfIntegerPowerLaws I P) (pm : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hE : ErfHeadHasItsMeaning I GE) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.conditions rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.body rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.result := by
  intro env hcs t hF
  simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * (k : 𝕜)⁻¹ := ⟨_, rfl⟩
  have hq3 : I.rootDefined κ 2 := by rw [hκe]; exact hk ▸ ‹I.rootDefined (c * (p + -2⁻¹)⁻¹) 2›
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact hk ▸ ‹¬I.root (c * (p + -2⁻¹)⁻¹) 2 = 0›
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hq3).trans (by rw [hκe, h]; simp)))
  have hκp : I.pi * c * (k : 𝕜)⁻¹ = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := pm _ hq3
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by rw [hm]; field_simp
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hE.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : 𝕜) := K.int_defined _ _ hc
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

theorem rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
        (InverseAndHalfIntegerPowerLaws.real E) (Section08_09.root_pi_mul_real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp
          [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

theorem rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
        (TrigAndExpLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E) (Section08_09.root_pi_mul_complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
          [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.withConstantsOffCut with id := "integration.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads

theorem rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads] <;> decide) rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts

/-- Require the order balance and the domain of the root in the written divisor. -/
def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions : CalculusRule := { rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:39"
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (-1)),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "n") (.int 0)] }

noncomputable def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads : List HeadSemantics := rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads

theorem rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (R :
    InverseAndHalfIntegerPowerLaws I P) (pm : ∀ u, I.rootDefined u 2 → I.rootDefined (I.pi * u) 2 ∧
      I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hEi : ErfiHeadHasItsMeaning I GEi) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.conditions rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.body rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.result := by
  intro env hcs t hF
  simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hEi.head, hEi.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * (k : 𝕜)⁻¹) := ⟨_, rfl⟩
  have hq3 : I.rootDefined κ 2 := by rw [hκe]; exact hk ▸ ‹I.rootDefined (-(c * (p + -2⁻¹)⁻¹)) 2›
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact hk ▸ ‹¬I.root (-(c * (p + -2⁻¹)⁻¹)) 2 = 0›
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hq3).trans (by rw [hκe, h]; simp)))
  have hκp : -(I.pi * c * (k : 𝕜)⁻¹) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := pm _ hq3
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by rw [hm]; field_simp
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : 𝕜) := K.int_defined _ _ hc
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

theorem rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
        (InverseAndHalfIntegerPowerLaws.real E) (Section08_09.root_pi_mul_real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfiHeadHasItsMeaning.real (by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp
          [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

theorem rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
        (TrigAndExpLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E) (Section08_09.root_pi_mul_complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE) (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
          [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.withConstantsOffCut with id := "integration.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads

theorem rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads] <;> decide) rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_off_all_cuts

end

end OSR.Rubi
