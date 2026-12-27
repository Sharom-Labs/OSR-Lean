module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi rule 9.1 #25 over ℝ and ℂ, for a function `u` of `x` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting` with other conditions, and with a function `u` of `x`. RUBI requires `a > 0` and `d < 0`. The
rule is wrong over ℂ as printed; RUBI's `Int` didn't reach this rule in our tests. The conditions are not enough: for `a = 1`, `b = i`, `c = -1`, `d = -1`, `m = 1/2`, `n = 1`, and `u = 1` the
integrand at `x = 1 - i/2` is `0.4972… - 0.8045… i`, and the derivative of RUBI's result has the opposite sign.
The rule needs `c > 0` there; `d < 0` is then not necessary. For an integer `m` it needs neither. Over ℝ the
conditions `a > 0` and `c > 0` imply `d < 0`. -/
def rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected : CalculusRule := {rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting with
  id := rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.id ++ "Corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p")))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["a", "b", "n", "m", "c", "d", "j", "p"]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .or (.int (.var "m")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "m")) (.gt (.var "c") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]}

/-- `(k⁻¹)^m w'^(-m) = w^m (k w w')^(-m)` where `w + w' = 2 a`, for an integer `m` or positive `a` and `k`. -/
def Section09_01Version4_16.PowersOfConjugateRootsLaw {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ a k m w w' : 𝕜, k ≠ 0 → w + w' = 2 * a → ((∃ i : ℤ, m = i) ∨ (I.lt 0 a ∧ I.lt 0 k)) →
    P.powDefined w m → P.powDefined (k * (w * w')) (-m) →
      P.powDefined w' (-m) ∧ P.powDefined k⁻¹ m ∧
        P.pow k⁻¹ m * P.pow w' (-m) = P.pow w m * P.pow (k * (w * w')) (-m)

theorem Section09_01Version4_16.inv_zpow_mul_zpow_neg_of_conjugates {𝕜 : Type} [Field 𝕜] {k w w' : 𝕜} (i : ℤ) (hk : k ≠ 0) (h1 : w ≠ 0) (h2 : w' ≠ 0) :
    k⁻¹ ^ i * w' ^ (-i) = w ^ i * (k * (w * w')) ^ (-i) := by
  have := zpow_ne_zero i h1
  rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg, zpow_neg]
  field_simp

theorem Section09_01Version4_16.powersOfConjugateRootsLaw_real : PowersOfConjugateRootsLaw FieldInterpretation.real PowerExtension.real := by
  intro a k m w w' hk hw h h1 h2
  change 0 < w ∨ (w ≠ 0 ∧ _) at h1
  change 0 < k * (w * w') ∨ (k * (w * w') ≠ 0 ∧ _) at h2
  change (0 < w' ∨ (w' ≠ 0 ∧ _)) ∧ (0 < k⁻¹ ∨ (k⁻¹ ≠ 0 ∧ _)) ∧ k⁻¹ ^ m * w' ^ (-m) = w ^ m * (k * (w * w')) ^ (-m)
  have w0 : w ≠ 0 := h1.elim ne_of_gt And.left
  have h0 : w' ≠ 0 := fun h => by simp [h] at h2
  by_cases hm : ∃ i : ℤ, m = i
  · obtain ⟨i, rfl⟩ := hm
    refine ⟨.inr ⟨h0, -i, by push_cast; rfl⟩, .inr ⟨inv_ne_zero hk, i, rfl⟩, ?_⟩
    have := inv_zpow_mul_zpow_neg_of_conjugates i hk w0 h0
    rw [← Int.cast_neg]
    simpa only [Real.rpow_intCast] using this
  · obtain ⟨ha, k0⟩ := h.resolve_left hm
    change 0 < k at k0
    replace h1 : 0 < w := h1.resolve_right fun h => hm h.2
    replace h2 : 0 < k * (w * w') := h2.resolve_right fun ⟨_, i, h⟩ => hm ⟨-i, by push_cast; linarith⟩
    have h3 : 0 < w' := (mul_pos_iff_of_pos_left h1).1 ((mul_pos_iff_of_pos_left k0).1 h2)
    refine ⟨.inl h3, .inl (inv_pos.2 k0), ?_⟩
    have := (Real.rpow_pos_of_pos h1 m).ne'
    rw [Real.mul_rpow k0.le (by positivity), Real.mul_rpow h1.le h3.le, Real.inv_rpow k0.le, Real.rpow_neg k0.le,
      Real.rpow_neg h1.le]
    field_simp

theorem Section09_01Version4_16.powersOfConjugateRootsLaw_complex : PowersOfConjugateRootsLaw FieldInterpretation.complex PowerExtension.complex := by
  intro a k m w w' hk hw h h1 h2
  change w ∈ Complex.slitPlane ∨ (w ≠ 0 ∧ _) at h1
  change k * (w * w') ∈ Complex.slitPlane ∨ (k * (w * w') ≠ 0 ∧ _) at h2
  change (w' ∈ Complex.slitPlane ∨ (w' ≠ 0 ∧ _)) ∧ (k⁻¹ ∈ Complex.slitPlane ∨ (k⁻¹ ≠ 0 ∧ _)) ∧
    k⁻¹ ^ m * w' ^ (-m) = w ^ m * (k * (w * w')) ^ (-m)
  have w0 : w ≠ 0 := h1.elim Complex.slitPlane_ne_zero And.left
  have h0 : w' ≠ 0 := fun h => by simp [h] at h2
  by_cases hm : ∃ i : ℤ, m = i
  · obtain ⟨i, rfl⟩ := hm
    refine ⟨.inr ⟨h0, -i, by push_cast; rfl⟩, .inr ⟨inv_ne_zero hk, i, rfl⟩, ?_⟩
    have := inv_zpow_mul_zpow_neg_of_conjugates i hk w0 h0
    rw [← Int.cast_neg]
    simpa only [Complex.cpow_intCast] using this
  · obtain ⟨ha, hk0⟩ := h.resolve_left hm
    obtain ⟨a, a0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r :=
      ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
    obtain ⟨k, k0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r :=
      ⟨k.re, hk0.2.2, Complex.ext rfl hk0.2.1⟩
    replace h1 := h1.resolve_right fun h => hm h.2
    replace h2 := h2.resolve_right fun ⟨_, i, h⟩ => hm ⟨-i, by push_cast; linear_combination -h⟩
    rw [Complex.mem_slitPlane_iff] at h1 h2
    have hi : w'.im = -w.im := by
      have := congrArg Complex.im hw
      simp at this
      linarith
    have key : w' ∈ Complex.slitPlane ∧ w.arg + w'.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases lt_trichotomy w.im 0 with h | h | h
      · have := Complex.arg_neg_iff.2 h
        have h3 : 0 < w'.im := by linarith
        have := Complex.arg_nonneg_iff.2 h3.le
        have m1 : w' ∈ Complex.slitPlane := .inr h3.ne'
        have := (Complex.arg_le_pi w').lt_of_ne (Complex.mem_slitPlane_iff_arg.1 m1).1
        exact ⟨m1, by linarith [Complex.neg_pi_lt_arg w], by linarith⟩
      · have h3 : w'.im = 0 := by rw [hi, h, neg_zero]
        have h4 : 0 < w.re := h1.resolve_right fun g => g h
        have h5 : 0 < w'.re := by
          have : 0 < k * (w.re * w'.re) := by simpa [h, h3] using h2
          exact (mul_pos_iff_of_pos_left h4).1 ((mul_pos_iff_of_pos_left k0).1 this)
        rw [Complex.arg_eq_zero_iff.2 ⟨h4.le, h⟩, Complex.arg_eq_zero_iff.2 ⟨h5.le, h3⟩]
        exact ⟨.inl h5, by simp [Real.pi_pos]⟩
      · have h3 : w'.im < 0 := by linarith
        have := Complex.arg_neg_iff.2 h3
        have := Complex.arg_nonneg_iff.2 h.le
        have := (Complex.arg_le_pi w).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 (.inr h.ne')).1
        exact ⟨.inr h3.ne, by linarith [Complex.neg_pi_lt_arg w'], by linarith⟩
    have k1 : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
    refine ⟨.inl key.1, .inl (by rw [← Complex.ofReal_inv]; exact .inl (by simpa using k0)), ?_⟩
    have z : w ^ m ≠ 0 := by simp [Complex.cpow_eq_zero_iff, w0]
    have e1 : ((k : ℂ) * (w * w')) ^ (-m) = (k : ℂ) ^ (-m) * (w * w') ^ (-m) := by
      refine Complex.mul_cpow ?_ _
      rw [Complex.arg_ofReal_of_nonneg k0.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rw [e1, Complex.mul_cpow (Set.Ioo_subset_Ioc_self key.2), Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg k0.le]; exact Real.pi_ne_zero.symm), Complex.cpow_neg (k : ℂ),
      Complex.cpow_neg w]
    field_simp

theorem rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (H : Section09_01Version4_16.PowersOfConjugateRootsLaw I P)
    (pos : ∀ u v, I.lt 0 u → I.lt 0 v → I.lt 0 (u * (v * v)⁻¹)) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.conditions rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.body
      rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.result rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected, rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c, env "d" = d, env "j" = j,
    env "p" = p at *
  obtain ⟨rfl, rfl, hq, ha, hc, hb, hd⟩ := hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have p1 := L.shift (e := 2 * n) 2 0 h2 rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_zero, mul_one, zpow_ofNat] at h5 ⊢
  generalize P.pow x n = X at *
  have e1 : c + d * X ^ 2 = -d * (b ^ 2)⁻¹ * ((a + b * X) * (a + -1 * b * X)) := by
    field_simp
    linear_combination hq
  have e2 : -1 * b ^ 2 * d⁻¹ = (-d * (b ^ 2)⁻¹)⁻¹ := by field_simp
  have hk : (∃ i : ℤ, m = i) ∨ (I.lt 0 a ∧ I.lt 0 (-d * (b ^ 2)⁻¹)) := by
    refine or_iff_not_imp_left.2 fun h => ⟨ha.resolve_left h, ?_⟩
    have a1 := ha.resolve_left h
    have a0 := (L.root_of_pos _ a1).2
    rw [show -d * (b ^ 2)⁻¹ = c * (a * a)⁻¹ by field_simp; linear_combination -hq]
    exact pos _ _ (hc.resolve_left h) a1
  rw [e1, neg_one_mul m] at h5 ⊢
  obtain ⟨g1, g2, g3⟩ := H a _ m _ _ (by simp [hb, hd]) (by ring) hk h3 h5
  rw [e2]
  refine ⟨⟨h1, h2, g1⟩, ⟨hd, g2⟩, ?_⟩
  linear_combination evalWithPowers I P (Function.update env "x" x) (.fn "u" (.args [.var "x"])) * g3

/-- No head has to be given a meaning: `u` is a function metavariable. -/
noncomputable def rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

theorem rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.heads rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected_holds_of_laws (.realWithHeads E) Section09_01Version4_16.powersOfConjugateRootsLaw_real fun _ _ hu hv =>
    mul_pos hu (inv_pos.2 (mul_pos hv hv))⟩

theorem rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.heads rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewritingCorrected_holds_of_laws (.complexWithHeads E) Section09_01Version4_16.powersOfConjugateRootsLaw_complex fun u v hu hv => by
    obtain ⟨r, r0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ u = r := ⟨u.re, hu.2.2, Complex.ext rfl hu.2.1⟩
    obtain ⟨q, q0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ v = r := ⟨v.re, hv.2.2, Complex.ext rfl hv.2.1⟩
    have e : (r : ℂ) * ((q : ℂ) * q)⁻¹ = ((r * (q * q)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact ⟨rfl, Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_pos r0 (inv_pos.2 (mul_pos q0 q0))⟩⟩

end OSR.Rubi
