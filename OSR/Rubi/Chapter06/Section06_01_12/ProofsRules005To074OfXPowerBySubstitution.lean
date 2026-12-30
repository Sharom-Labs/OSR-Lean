module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules019To020
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules027To028
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_01_12.RefutationsOfCoshIntegralAtNegativeArgument -- shake: keep (export discovers this refutation here)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule029XPowerTimesSinhOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule030XPowerTimesCoshOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule038XPowerTimesPowerOfCoshOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule045XPowerTimesPowerOfSinhOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule046XPowerTimesPowerOfCoshOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule047XPowerTimesPowerOfSinhOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRules001To024 -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRules031To033OfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRules034To037OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRules039To040OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter06.Section06_01_12.ProofsRules048To050OfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: substitutions `x → 1/x` and `x → (e x)^(-1/k)`, integration by parts,
and `cosh(d x^n)/x` over ℂ

The rules come in pairs for `sinh` and `cosh`; most lemmas are for any function `f`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ## Powers of `e x` -/

variable (I P) in
/-- A positive factor of the base changes nothing about where a power is defined. -/
def Section06_01_12.PosProduct : Prop := ∀ e u p : 𝕜, I.lt 0 e → P.powDefined u p → P.powDefined (e * u) p

theorem Section06_01_12.PosProduct.real (E : HeadInterpretation ℝ) : PosProduct (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := by
  rintro e u p (he : 0 < e) (h | ⟨h, k, rfl⟩)
  · exact .inl (mul_pos he h)
  · exact .inr ⟨mul_ne_zero he.ne' h, k, rfl⟩

theorem Section06_01_12.PosProduct.complex (E : HeadInterpretation ℂ) : PosProduct (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) := by
  rintro e u p he h
  obtain ⟨-, him, hre⟩ : (0 : ℂ).im = 0 ∧ e.im = 0 ∧ (0 : ℂ).re < e.re := he
  have hr : e = (e.re : ℂ) := Complex.ext rfl (by simpa using him)
  have h0 : 0 < e.re := by simpa using hre
  rcases h with h | ⟨h, k, rfl⟩
  · refine .inl ?_
    rw [hr]
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact h.imp (mul_pos h0) (mul_ne_zero h0.ne')
  · refine .inr ⟨mul_ne_zero (fun h => ?_) h, k, rfl⟩
    rw [h] at h0
    simp at h0

theorem Section06_01_12.PosProduct.real_without_heads : PosProduct FieldInterpretation.real PowerExtension.real := real FieldInterpretation.real.ext

theorem Section06_01_12.PosProduct.complex_without_heads : PosProduct FieldInterpretation.complex PowerExtension.complex := complex FieldInterpretation.complex.ext

/-- `(e v)^n = e^n v^n` for an integer `n` or a positive `e`. -/
theorem Section06_01_12.mul_pow_of_int_or_pos (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : PosProduct I P) {e v n : 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (he : e ≠ 0) (hv : P.powDefined v n) :
    P.powDefined (e * v) n ∧ P.powDefined e n ∧ P.pow (e * v) n = P.pow e n * P.pow v n := by
  have h1 : P.powDefined (e * v) n := h.elim
    (fun ⟨k, hk⟩ => hk ▸ K.int_defined _ _ (mul_ne_zero he (K.ne_zero _ _ hv))) (T _ _ _ · hv)
  exact ⟨h1, A.mul_base e v n h h1 hv⟩

/-! ## The substitution `x → 1/x`, #5 #6 #49 #50 -/

theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.body
      rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.result rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution_holds_complex : rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.body
      rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.result rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution_holds_complex : rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body
      rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_right_swapped (.variable_pow_of_reciprocal_substitution K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body
      rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_right_swapped (.variable_pow_of_reciprocal_substitution K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

/-! ## Integration by parts, #27 #28 -/

/-- The derivative of `e^(n-1) (e v)^(m-n+1) g(c + d v^n) / (d n)` less its second part. -/
theorem Section06_01_12.hasDerivAt_x_power_mul_function_parts (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : PosProduct I P) {g g' : 𝕜 → 𝕜}
    (hg : ∀ u, HasDerivAt g (g' u) u) {c d e m n t : 𝕜} {Φ : 𝕜 → 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (hd : d ≠ 0) (hn : n ≠ 0)
    (h1 : P.powDefined (e * t) m) (h2 : P.powDefined t n)
    (hΦ : HasDerivAt Φ (P.pow (e * t) (m + -n) * g (c + d * P.pow t n)) t) :
    HasDerivAt (fun v => P.pow e (n + -1) * P.pow (e * v) (m + -n + 1) * g (c + d * P.pow v n) *
        (d * n)⁻¹ + -P.pow e n * (m + -n + 1) * (d * n)⁻¹ * Φ v)
      (P.pow (e * t) m * g' (c + d * P.pow t n)) t := by
  have het := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul het
  have ht := K.ne_zero _ _ h2
  obtain ⟨h3, h4, e3⟩ := mul_pow_of_int_or_pos K A T h he h2
  obtain ⟨h5, e5⟩ := A.mul_int _ _ (-1) h3
  rw [show n * ((-1 : ℤ) : 𝕜) = -n by push_cast; ring] at h5
  obtain ⟨h6, -⟩ := A.add _ _ _ h1 h5
  have h7 := K.defined_of_eq_add_int 1 h6 (q := m + -n + 1) (by push_cast; ring)
  have em : P.pow (e * t) m = P.pow (e * t) (m + -n) * (P.pow e n * P.pow t n) := by
    rw [← e3, ← (A.add _ _ _ h6 h3).2]
    congr 1
    ring
  have H := ((((K.hasDerivAt_const_mul_pow_div h7).const_mul (P.pow e (n + -1))).fun_mul ((hg _).comp t
    (((K.hasDerivAt_pow_div h2).const_mul d).const_add c))).mul_const (d * n)⁻¹).fun_add
      (hΦ.const_mul (-P.pow e n * (m + -n + 1) * (d * n)⁻¹))
  refine H.congr_deriv ?_
  rw [em, K.pow_eq_pow_mul_zpow 1 het (p := m + -n) (q := m + -n + 1) (by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) he (p := n) (q := n + -1) (by push_cast; ring)]
  simp only [Function.comp_apply, zpow_one, zpow_neg_one]
  generalize P.pow (e * t) (m + -n) = X
  generalize P.pow t n = Y
  generalize P.pow e n = Z
  generalize g (c + d * Y) = G
  generalize g' (c + d * Y) = G'
  field_simp
  ring

/-- Where the integrand is defined, so are the parts. -/
theorem Section06_01_12.powDefined_parts_of_powDefined (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : PosProduct I P) {e m n t : 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (h1 : P.powDefined (e * t) m) (h2 : P.powDefined t n) :
    P.powDefined (e * t) (m + -n) ∧ P.powDefined (e * t) (m + -n + 1) ∧
      P.powDefined e (n + -1) ∧ P.powDefined e n := by
  have he : e ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  obtain ⟨h3, h4, -⟩ := mul_pow_of_int_or_pos K A T h he h2
  have h5 := (A.mul_int _ _ (-1) h3).1
  rw [show n * ((-1 : ℤ) : 𝕜) = -n by push_cast; ring] at h5
  have h6 := (A.add _ _ _ h1 h5).1
  exact ⟨h6, K.defined_of_eq_add_int 1 h6 (by push_cast; ring), K.defined_of_eq_add_int (-1) h4 (by push_cast; ring),
    h4⟩

theorem rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : Section06_01_12.PosProduct I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.conditions rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.body rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.result rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hn, hd, hn0⟩ := hcs
  have hP := hF.1.and hF.2 |>.mono fun v hv => Section06_01_12.powDefined_parts_of_powDefined K A T hn hv.1 hv.2
  refine ⟨⟨hP.mono fun _ h => h.1, hF.2⟩, fun Φ hΦ => ⟨⟨⟨⟨⟨hP.self_of_nhds.2.2.1,
    hP.mono fun _ h => h.2.1⟩, hF.2⟩, .inl ⟨hd, hn0⟩⟩, hP.self_of_nhds.2.2.2, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine ((Section06_01_12.hasDerivAt_x_power_mul_function_parts K A T fc.cosh hn hd hn0 hF.1.self_of_nhds hF.2.self_of_nhds
    hΦ).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp only [K.pow_neg_one]
  ring

theorem rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction_holds_real : rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real Section06_01_12.PosProduct.real_without_heads TrigAndExpLaws.real

theorem rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule027XPowerTimesSinhOfBinomialReduction_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex Section06_01_12.PosProduct.complex_without_heads TrigAndExpLaws.complex

theorem rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : Section06_01_12.PosProduct I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.conditions rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.result rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hn, hd, hn0⟩ := hcs
  have hP := hF.1.and hF.2 |>.mono fun v hv => Section06_01_12.powDefined_parts_of_powDefined K A T hn hv.1 hv.2
  refine ⟨⟨hP.mono fun _ h => h.1, hF.2⟩, fun Φ hΦ => ⟨⟨⟨⟨⟨hP.self_of_nhds.2.2.1,
    hP.mono fun _ h => h.2.1⟩, hF.2⟩, .inl ⟨hd, hn0⟩⟩, hP.self_of_nhds.2.2.2, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine ((Section06_01_12.hasDerivAt_x_power_mul_function_parts K A T fc.sinh hn hd hn0 hF.1.self_of_nhds hF.2.self_of_nhds
    hΦ).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp only [K.pow_neg_one]
  ring

theorem rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction_holds_real : rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real Section06_01_12.PosProduct.real_without_heads TrigAndExpLaws.real

theorem rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule028XPowerTimesCoshOfBinomialReduction_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex Section06_01_12.PosProduct.complex_without_heads TrigAndExpLaws.complex

/-! ## `x^(n-1) sinh(a + b x^n)^p cosh(a + b x^n)`, #73 #74 -/

theorem Section06_01_12.hasDerivAt_power_of_function_of_binomial (K : PowerDerivativeLaws I P) {g g' : 𝕜 → 𝕜} (hg : ∀ u, HasDerivAt g (g' u) u)
    {a b n p t : 𝕜} (hp : p + 1 ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) (h1 : P.powDefined t n)
    (h2 : P.powDefined (g (a + b * P.pow t n)) p) :
    HasDerivAt (fun v => P.pow (g (a + b * P.pow v n)) (p + 1) * (b * n * (p + 1))⁻¹)
      (P.pow t (n + -1) * P.pow (g (a + b * P.pow t n)) p * g' (a + b * P.pow t n)) t := by
  have h3 := K.defined_of_eq_add_int 1 h2 (q := p + 1) (by push_cast; ring)
  refine ((K.hasDerivAt_comp_div (f := fun v => g (a + b * P.pow v n)) h3 ((hg _).comp t
    (((K.hasDerivAt_pow_div h1).const_mul b).const_add a))).mul_const _).congr_deriv ?_
  have ht := K.ne_zero _ _ h1
  have h0 := K.ne_zero _ _ h2
  rw [K.pow_eq_pow_mul_zpow 1 h0 (p := p) (q := p + 1) (by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) ht (p := n) (q := n + -1) (by push_cast; ring)]
  simp only [zpow_one, zpow_neg_one]
  field_simp

theorem rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm.conditions rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm.body rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hp, hb, hn⟩ := hcs
  have hp' : p + 1 ≠ 0 := fun h => hp (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨⟨hF.1.2.1, hF.1.2.2.mono fun v hv => K.defined_of_eq_add_int 1 hv (by push_cast; ring)⟩,
    .inl ⟨⟨hb, hn⟩, hp'⟩⟩, ?_⟩
  refine ((Section06_01_12.hasDerivAt_power_of_function_of_binomial K fc.sinh hp' hb hn hF.2.self_of_nhds
    hF.1.2.2.self_of_nhds).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp

theorem rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm_holds_real : rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm.HoldsForAllExponents .real := rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm_holds_complex : rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule073XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialClosedForm_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm.conditions rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm.body rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hp, hb, hn⟩ := hcs
  have hp' : p + 1 ≠ 0 := fun h => hp (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨⟨hF.1.2.1, hF.1.2.2.mono fun v hv => K.defined_of_eq_add_int 1 hv (by push_cast; ring)⟩,
    .inl ⟨⟨hb, hn⟩, hp'⟩⟩, ?_⟩
  refine ((Section06_01_12.hasDerivAt_power_of_function_of_binomial K fc.cosh hp' hb hn hF.2.self_of_nhds
    hF.1.2.2.self_of_nhds).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp

theorem rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm_holds_real : rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm.HoldsForAllExponents .real := rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm_holds_complex : rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule074XPowerTimesPowerOfCoshOfBinomialTimesSinhOfBinomialClosedForm_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-! ## The substitution `x → (e x)^(-1/k)`, #51 #52 -/

/-- What the substitution `y = (e v)^(-1/k)`, `k` the denominator of `q`, does to the integrand. -/
theorem Section06_01_12.pow_eq_under_inverse_root_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : PosProduct I P) (R : PowersOfReciprocalsLaw P)
    (L : PowersOfNaturalRootsLaw P) {e n v : 𝕜} {q : ℚ} (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e)
    (h1 : P.powDefined (e * v) q) (h2 : P.powDefined v n) :
    P.powDefined (e * v) (q.den : 𝕜)⁻¹ ∧ P.powDefined e n ∧
      P.powDefined (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * n) ∧
      (P.pow (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * n))⁻¹ * (P.pow e n)⁻¹ = P.pow v n ∧
      P.powDefined (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * (q + 1) + 1) ∧
      P.pow (e * v) q = -(q.den * e⁻¹) *
        ((P.pow (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * (q + 1) + 1))⁻¹ *
          (-((P.pow (e * v) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
            ((q.den : 𝕜)⁻¹ * P.pow (e * v) ((q.den : 𝕜)⁻¹ - 1) * e))) := by
  have hev := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul hev
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hr := A.root_defined K h1
  have hy := A.ne_zero _ _ hr
  obtain ⟨h3, h4, e3⟩ := mul_pow_of_int_or_pos K A T h he h2
  obtain ⟨h5, e5⟩ := L _ n q.den q.den_ne_zero hr h3
  obtain ⟨h6, e6⟩ := A.mul_int _ _ (-1) h5
  obtain ⟨h7, e7⟩ := R _ _ h6
  have en : -((q.den : 𝕜) * n * ((-1 : ℤ) : 𝕜)) = q.den * n := by push_cast; ring
  rw [en] at h7 e7
  have hN : (q.den : 𝕜) * (q + 1) + 1 = ((q.num + q.den + 1 : ℤ) : 𝕜) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hb : P.pow (e * v) (q.den : 𝕜)⁻¹ ^ q.den = e * v := by
    have := (A.mul_int _ _ q.den hr).2
    rw [zpow_natCast] at this
    rw [← this, Int.cast_natCast, inv_mul_cancel₀ hk, K.pow_one]
  have eq : P.pow (e * v) q = P.pow (e * v) (q.den : 𝕜)⁻¹ ^ q.num := by
    rw [← (A.mul_int _ _ q.num hr).2, Rat.cast_def]
    congr 1
    field_simp
  refine ⟨hr, h4, h7, ?_, hN ▸ K.int_defined _ _ (inv_ne_zero hy), ?_⟩
  · rw [e7, e6, e5, e3, zpow_neg_one, inv_inv, mul_comm (P.pow e n)]
    exact mul_inv_cancel_right₀ (A.ne_zero _ _ h4) _
  · rw [hN, K.pow_int, eq, K.pow_eq_pow_mul_zpow (-1) hev (p := (q.den : 𝕜)⁻¹) (q := (q.den : 𝕜)⁻¹ - 1)
      (by push_cast; ring), zpow_neg_one]
    generalize P.pow (e * v) (q.den : 𝕜)⁻¹ = y at *
    rw [← hb, inv_zpow, inv_inv, zpow_add₀ hy, zpow_add₀ hy, zpow_natCast, zpow_one]
    field_simp

theorem rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : Section06_01_12.PosProduct I P)
    (R : PowersOfReciprocalsLaw P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals
      rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I.toInt?_eq, fc.sinh_def] at hcs hF
  obtain ⟨hn, q, hq⟩ := hcs
  obtain ⟨hD, eD⟩ := D.evalWithPowers_denominator_eq_den (P := P) (A := env) (m := "m") hq
  simp only [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, true_and] at hD eD
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp [rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one,
    fc.sinh_def, hD, eD, hk]
  rw [hq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  have H := (hF.1.and hF.2.1).mono fun v hv => Section06_01_12.pow_eq_under_inverse_root_substitution K A T R L hn hv.1 hv.2
  obtain ⟨h1, h2, h3, e3, h4, e4⟩ := H.self_of_nhds
  have he : e ≠ 0 := K.ne_zero _ _ h2
  have hy : ∀ᶠ v in 𝓝 t, P.pow (e * v) (q.den : 𝕜)⁻¹ ≠ 0 := H.mono fun v h => A.ne_zero _ _ h.1
  have hs : HasStrictDerivAt (fun v => (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹)
      (-((P.pow (e * t) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
        ((q.den : 𝕜)⁻¹ * P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) * e)) t := by
    have hl : HasStrictDerivAt (fun v => e * v) e t := by
      simpa using (hasStrictDerivAt_id t).const_mul e
    exact (hasStrictDerivAt_inv hy.self_of_nhds).comp t ((K.hasStrictDerivAt h1).comp t hl)
  refine ⟨⟨H.mono fun v h => h.1, hy.mono fun v h => .inl h⟩, -(q.den * e⁻¹), _, hs, ?_, ⟨⟨⟨⟨h2, H.mono fun v h => h.2.2.1⟩,
        H.mono fun v h => .inl ⟨A.ne_zero _ _ h2, A.ne_zero _ _ h.2.2.1⟩⟩, ?_⟩,
        H.mono fun v h => h.2.2.2.2.1, H.mono fun v h => .inl (A.ne_zero _ _ h.2.2.2.2.1)⟩,
    ?_, fun Φ v => ⟨.inl he, by ring⟩⟩
  · have h5 : P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) ≠ 0 :=
      A.ne_zero _ _ (K.defined_of_eq_add_int (-1) h1 (by push_cast; ring))
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hy.self_of_nhds)))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) h5) he)
  · filter_upwards [H, hF.2.2] with v h h'
    rwa [h.2.2.2.1]
  · rw [e3, e4]
    ring

theorem rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.real E) (.realWithHeads E) (.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl) (.realWithHeads E)⟩

theorem rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complex E) (.complexWithHeads E)
    (.complexWithHeads E) (hE Heads.denominator (by simp [rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl) (.complexWithHeads E)⟩

theorem rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : Section06_01_12.PosProduct I P)
    (R : PowersOfReciprocalsLaw P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals
      rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I.toInt?_eq, fc.cosh_def] at hcs hF
  obtain ⟨hn, q, hq⟩ := hcs
  obtain ⟨hD, eD⟩ := D.evalWithPowers_denominator_eq_den (P := P) (A := env) (m := "m") hq
  simp only [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, true_and] at hD eD
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp [rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one,
    fc.cosh_def, hD, eD, hk]
  rw [hq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  have H := (hF.1.and hF.2.1).mono fun v hv => Section06_01_12.pow_eq_under_inverse_root_substitution K A T R L hn hv.1 hv.2
  obtain ⟨h1, h2, h3, e3, h4, e4⟩ := H.self_of_nhds
  have he : e ≠ 0 := K.ne_zero _ _ h2
  have hy : ∀ᶠ v in 𝓝 t, P.pow (e * v) (q.den : 𝕜)⁻¹ ≠ 0 := H.mono fun v h => A.ne_zero _ _ h.1
  have hs : HasStrictDerivAt (fun v => (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹)
      (-((P.pow (e * t) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
        ((q.den : 𝕜)⁻¹ * P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) * e)) t := by
    have hl : HasStrictDerivAt (fun v => e * v) e t := by
      simpa using (hasStrictDerivAt_id t).const_mul e
    exact (hasStrictDerivAt_inv hy.self_of_nhds).comp t ((K.hasStrictDerivAt h1).comp t hl)
  refine ⟨⟨H.mono fun v h => h.1, hy.mono fun v h => .inl h⟩, -(q.den * e⁻¹), _, hs, ?_, ⟨⟨⟨⟨h2, H.mono fun v h => h.2.2.1⟩,
        H.mono fun v h => .inl ⟨A.ne_zero _ _ h2, A.ne_zero _ _ h.2.2.1⟩⟩, ?_⟩,
        H.mono fun v h => h.2.2.2.2.1, H.mono fun v h => .inl (A.ne_zero _ _ h.2.2.2.2.1)⟩,
    ?_, fun Φ v => ⟨.inl he, by ring⟩⟩
  · have h5 : P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) ≠ 0 :=
      A.ne_zero _ _ (K.defined_of_eq_add_int (-1) h1 (by push_cast; ring))
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hy.self_of_nhds)))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) h5) he)
  · filter_upwards [H, hF.2.2] with v h h'
    rwa [h.2.2.2.1]
  · rw [e3, e4]
    ring

theorem rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.real E) (.realWithHeads E) (.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl) (.realWithHeads E)⟩

theorem rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complex E) (.complexWithHeads E)
    (.complexWithHeads E) (hE Heads.denominator (by simp [rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl) (.complexWithHeads E)⟩

/-! ## The substitution `x → 1/x` with the locally constant factor `(e x)^m (1/x)^m`, #53 #54 -/

/-- `(e v)^m (1/v)^m` is locally constant. -/
theorem Section06_01_12.hasDerivAt_scaled_pow_mul_pow_inv_zero (K : PowerDerivativeLaws I P) {e m v : 𝕜} (h1 : P.powDefined (e * v) m)
    (h2 : P.powDefined v⁻¹ m) :
    HasDerivAt (fun v => -P.pow (e * v) m * P.pow v⁻¹ m) 0 v := by
  have hev := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul hev
  have hv : v ≠ 0 := right_ne_zero_of_mul hev
  refine ((K.hasDerivAt_const_mul_pow_div h1).fun_neg.fun_mul (K.hasDerivAt_comp_div (f := fun v => v⁻¹) h2
    (hasDerivAt_inv hv))).congr_deriv ?_
  field_simp
  ring

/-- Off the cut of `(1/x)^m`, that is where `x` is not a negative real number. -/
theorem rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have R := PowersOfReciprocalsLaw.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution, CalculusRule.HoldsForIntegrandWithPowers]
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (by decide) fun env _ =>
    ⟨fun v => -(PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"),
      fun v => v⁻¹, fun v hd => ?_⟩
  obtain ⟨hF, hc⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hs : v ∈ Complex.slitPlane := by simpa [DefinedWithPowers, evalWithPowers] using hc
  have hv := Complex.slitPlane_ne_zero hs
  have hi : ∀ p, (PowerExtension.complexWithHeads E).powDefined v⁻¹ p := fun p =>
    .inl (reciprocal_mem_slitPlane hs)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp [DefinedWithPowers, evalWithPowers, fc.sinh_def] at hF
  have hm := K.pow_eq_pow_mul_zpow 2 (inv_ne_zero hv) (p := env "m") (q := env "m" + 2) (by push_cast; ring)
  have hn : (PowerExtension.complexWithHeads E).pow v⁻¹ (-env "n") = (PowerExtension.complexWithHeads E).pow v (env "n") :=
    (R _ _ hF.2.1).2
  have h0 := A.ne_zero _ _ (hi (env "m"))
  refine ⟨Section06_01_12.hasDerivAt_scaled_pow_mul_pow_inv_zero K hF.1 (hi _), by simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hv],
    fun E' hE' hx => ?_, ?_, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hx, hv, hE' "e", hE' "m", hF.1, hi]
  · simp [DefinedWithPowers, evalWithPowers, hn, fc.sinh_def, hF.2.2, hi, hm, h0, hv]
  · simp [evalWithPowers, K.pow_neg_one, hn, hm]
    generalize (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m") = y at *
    field_simp

/-- Off the cut of `(1/x)^m`, that is where `x` is not a negative real number. -/
theorem rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have R := PowersOfReciprocalsLaw.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution, CalculusRule.HoldsForIntegrandWithPowers]
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (by decide) fun env _ =>
    ⟨fun v => -(PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"),
      fun v => v⁻¹, fun v hd => ?_⟩
  obtain ⟨hF, hc⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hs : v ∈ Complex.slitPlane := by simpa [DefinedWithPowers, evalWithPowers] using hc
  have hv := Complex.slitPlane_ne_zero hs
  have hi : ∀ p, (PowerExtension.complexWithHeads E).powDefined v⁻¹ p := fun p =>
    .inl (reciprocal_mem_slitPlane hs)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp [DefinedWithPowers, evalWithPowers, fc.cosh_def] at hF
  have hm := K.pow_eq_pow_mul_zpow 2 (inv_ne_zero hv) (p := env "m") (q := env "m" + 2) (by push_cast; ring)
  have hn : (PowerExtension.complexWithHeads E).pow v⁻¹ (-env "n") = (PowerExtension.complexWithHeads E).pow v (env "n") :=
    (R _ _ hF.2.1).2
  have h0 := A.ne_zero _ _ (hi (env "m"))
  refine ⟨Section06_01_12.hasDerivAt_scaled_pow_mul_pow_inv_zero K hF.1 (hi _), by simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hv],
    fun E' hE' hx => ?_, ?_, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hx, hv, hE' "e", hE' "m", hF.1, hi]
  · simp [DefinedWithPowers, evalWithPowers, hn, fc.cosh_def, hF.2.2, hi, hm, h0, hv]
  · simp [evalWithPowers, K.pow_neg_one, hn, hm]
    generalize (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m") = y at *
    field_simp

/-! ## `cosh(d x^n) / x` over ℂ, #20 -/

theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads rubi06_01_12Rule020CoshOfXPowerOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads, Heads.coshIntegral], fun E hE =>
    ⟨branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedForm]) (by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedForm]) (by decide)
      (by decide), ?_⟩⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have chi := Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads]))
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm, CalculusRule.HoldsForIntegrandWithPowers]
  intro env hcs t hF
  replace hF := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, chi.head, chi.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  refine ⟨⟨hF.2, .inl hcs.2⟩, ?_⟩
  have hp := hF.2.1.self_of_nhds
  have ht := K.ne_zero _ _ hp
  obtain ⟨G', hG, hG'⟩ := chi.deriv _ hF.2.2.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_pow_div hp).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  change _ = FieldInterpretation.complex.fn .cosh _ * _
  rw [← hG']
  have := hcs.2
  field_simp

end

end OSR.Rubi
