module

public import OSR.FractionalPower.Functions
public import OSR.Heads.Hypergeometric2F1
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# `Hypergeometric2F1` in rule proofs

`Hypergeometric2F1DerivativeLaws I P F Off` collects what the proofs of the rules with `Hypergeometric2F1` use, for the
real and the complex interpretation: `F` is the function and `Off z` says that `z` is off its cut.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Powers and a function with the cut `[1, ∞)`: `Off z` says that `z` is off the cut. -/
structure PowerOffCutLaws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (Off : 𝕜 → Prop) : Prop where
  off : ∀ u p, P.powDefined u p → (∀ k : ℤ, p ≠ k) → Off (1 - u)
  scale : ∀ e u p, I.lt 0 e → P.powDefined u p → P.powDefined (e * u) p
  inv_pos : ∀ e, I.lt 0 e → I.lt 0 e⁻¹ ∧ e ≠ 0
  pos : ∀ e, I.lt 0 e → ¬IsNonpositiveInteger e

theorem PowerOffCutLaws.real (E : HeadInterpretation ℝ) :
    PowerOffCutLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (· < 1) := by
  refine ⟨fun u p hu hp => ?_, fun e u p he hu => ?_, fun e he => ⟨_root_.inv_pos.2 he, ne_of_gt he⟩,
    fun e he => ?_⟩
  · rcases hu with hu | ⟨-, k, hk⟩
    · exact sub_lt_self 1 hu
    · exact absurd hk (hp k)
  · exact hu.imp (mul_pos he) fun ⟨h1, h2⟩ => ⟨mul_ne_zero (ne_of_gt he) h1, h2⟩
  · rintro ⟨n, hn⟩
    have h1 : 0 < e := he
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

theorem PowerOffCutLaws.complex (E : HeadInterpretation ℂ) : PowerOffCutLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    (fun z => 1 - z ∈ Complex.slitPlane) := by
  have pos : ∀ e : ℂ, FieldInterpretation.complex.lt 0 e → ∃ r : ℝ, 0 < r ∧ e = r := fun e ⟨_, h1, h2⟩ =>
    ⟨e.re, by simpa using h2, Complex.ext rfl (by simpa using h1)⟩
  refine ⟨fun u p hu hp => ?_, fun e u p he hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rcases hu with hu | ⟨-, k, hk⟩
    · simpa using hu
    · exact absurd hk (hp k)
  · obtain ⟨r, hr, rfl⟩ := pos e he
    refine hu.imp (fun h => ?_) fun ⟨h1, h2⟩ =>
      ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h1, h2⟩
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simpa [hr.ne', hr] using h
  · obtain ⟨r, hr, rfl⟩ := pos e he
    refine ⟨?_, Complex.ofReal_ne_zero.2 hr.ne'⟩
    show (0 : ℂ).im = 0 ∧ ((r : ℂ)⁻¹).im = 0 ∧ (0 : ℂ).re < ((r : ℂ)⁻¹).re
    rw [← Complex.ofReal_inv]
    simpa using hr
  · obtain ⟨r, hr, rfl⟩ := pos e he
    rintro ⟨n, hn⟩
    have h1 : r = -(n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

/-- A power of `w`, for `e > 0`, in terms of `e⁻¹ w`. -/
theorem PowerOffCutLaws.split {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {Off : 𝕜 → Prop} (H : PowerOffCutLaws I P Off) (A : PowerAlgebraLaws I P) {e w p : 𝕜} (he : I.lt 0 e)
    (hw : P.powDefined w p) :
    P.powDefined (e⁻¹ * w) p ∧ P.powDefined e p ∧ P.pow w p = P.pow e p * P.pow (e⁻¹ * w) p := by
  obtain ⟨h1, h0⟩ := H.inv_pos e he
  have h2 := H.scale _ _ _ h1 hw
  have e1 : w = e * (e⁻¹ * w) := by field_simp
  obtain ⟨h3, h4⟩ := A.mul_base e (e⁻¹ * w) p (Or.inr he) (e1 ▸ hw) h2
  exact ⟨h2, h3, by rw [← h4, ← e1]⟩

structure Hypergeometric2F1DerivativeLaws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜) (Off : 𝕜 → Prop) : Prop extends PowerOffCutLaws I P Off where
  head : ∀ a b c z, I.ext.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = F a b c z
  dom : ∀ a b c z, I.ext.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain Off a b c z
  symm : ∀ a b c z, c = b + 1 ∨ c = a + 1 → F a b c z = F b a c z
  deriv : ∀ a b z, ¬IsNonpositiveInteger b → Off z ∨ IsNonpositiveInteger a →
    ∃ F', HasDerivAt (F a b (b + 1)) F' z ∧ z * F' + b * F a b (b + 1) z = b * P.pow (1 - z) (-a)

namespace Hypergeometric2F1DerivativeLaws

theorem real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.hypergeometric2F1 ∈ l)
    (hE : E.Admits HeadSemantics.real l) :
    Hypergeometric2F1DerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) realHypergeometric2F1 (· < 1) := by
  have h := hE Heads.hypergeometric2F1 hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at h
  refine ⟨.real E, fun a b c z => (h _).1, fun a b c z => (h _).2, fun a b c z hc => ?_,
    fun a b z hb hz => realHypergeometric2F1_deriv hb hz⟩
  unfold realHypergeometric2F1
  rw [hypergeometric2F1_symm]
  exact hc.imp (fun h => by rw [h]; push_cast; rfl) (fun h => by rw [h]; push_cast; rfl)

theorem complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.hypergeometric2F1 ∈ l)
    (hE : E.Admits HeadSemantics.complex l) :
    Hypergeometric2F1DerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) hypergeometric2F1
      (fun z => 1 - z ∈ Complex.slitPlane) := by
  have h := hE Heads.hypergeometric2F1 hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at h
  exact ⟨.complex E, fun a b c z => (h _).1, fun a b c z => (h _).2,
    fun a b c z hc => hypergeometric2F1_symm _ hc,
    fun a b z hb hz => hypergeometric2F1_deriv hb hz⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem not_isNonpositiveInteger_of_ne_intCast {p : 𝕜} (hp : ∀ k : ℤ, p ≠ k) : ¬IsNonpositiveInteger p :=
  not_isNonpositiveInteger_iff.2 fun m h => hp (-m) (by push_cast; exact h)

theorem half_not_isNonpositiveInteger [CharZero 𝕜] {h : 𝕜} (e : 2 * h = 1) : ¬IsNonpositiveInteger h :=
  not_isNonpositiveInteger_iff.2 fun m hm => by
    have h1 : ((1 + 2 * m : ℕ) : 𝕜) = 0 := by push_cast; linear_combination 2 * hm - e
    have := Nat.cast_eq_zero.1 h1
    omega

/-- The function of `v` in a rule's result, where `1 - z` has a power with an exponent `-a` that is
not an integer. -/
theorem comp (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p t z' : 𝕜} {z : 𝕜 → 𝕜} (hb : ¬IsNonpositiveInteger b)
    (hc : c = b + 1) (hp : p = -a) (ha : ∀ k : ℤ, p ≠ k) (hd : P.powDefined (1 - z t) p)
    (hz : HasDerivAt z z' t) :
    Hypergeometric2F1Domain Off a b c (z t) ∧
      ∃ F', HasDerivAt (fun v => F a b c (z v)) (F' * z') t ∧
        z t * F' + b * F a b c (z t) = b * P.pow (1 - z t) p := by
  subst hc hp
  have ho : Off (z t) := by simpa using H.off _ _ hd ha
  obtain ⟨F', h1, h2⟩ := H.deriv a b (z t) hb (Or.inl ho)
  exact ⟨Or.inl ⟨rfl, hb, Or.inl ho⟩, F', h1.comp t hz, h2⟩

/-- `comp` with the first two parameters exchanged. -/
theorem comp_symm (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p t z' : 𝕜} {z : 𝕜 → 𝕜} (hb : ¬IsNonpositiveInteger b)
    (hc : c = b + 1) (hp : p = -a) (ha : ∀ k : ℤ, p ≠ k) (hd : P.powDefined (1 - z t) p)
    (hz : HasDerivAt z z' t) :
    Hypergeometric2F1Domain Off b a c (z t) ∧
      ∃ F', HasDerivAt (fun v => F b a c (z v)) (F' * z') t ∧
        z t * F' + b * F b a c (z t) = b * P.pow (1 - z t) p := by
  obtain ⟨h1, F', h2, h3⟩ := H.comp hb hc hp ha hd hz
  have e : ∀ w, F b a c w = F a b c w := fun w => H.symm _ _ _ _ (Or.inr hc)
  simp only [e]
  exact ⟨h1.symm, F', h2, h3⟩

/-- A factor `y` in front of the function with `y' = b ρ y`, where `z' = ρ z`. -/
theorem hasDerivAt_factor_mul (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p t ρ : 𝕜} {y z : 𝕜 → 𝕜} (hb : ¬IsNonpositiveInteger b)
    (hc : c = b + 1) (hp : p = -a) (ho : Off (z t))
    (hy : HasDerivAt y (b * ρ * y t) t) (hz : HasDerivAt z (ρ * z t) t) :
    HasDerivAt (fun v => y v * F a b c (z v)) (b * ρ * y t * P.pow (1 - z t) p) t := by
  subst hc hp
  obtain ⟨F', h1, h2⟩ := H.deriv a b (z t) hb (Or.inl ho)
  refine (hy.fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp]
  linear_combination ρ * y t * h2

/-- `hasDerivAt_factor_mul` with the first two parameters exchanged. -/
theorem hasDerivAt_factor_mul_symm (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p t ρ : 𝕜} {y z : 𝕜 → 𝕜}
    (hb : ¬IsNonpositiveInteger b) (hc : c = b + 1) (hp : p = -a) (ho : Off (z t))
    (hy : HasDerivAt y (b * ρ * y t) t) (hz : HasDerivAt z (ρ * z t) t) :
    HasDerivAt (fun v => y v * F b a c (z v)) (b * ρ * y t * P.pow (1 - z t) p) t := by
  have e : ∀ w, F b a c w = F a b c w := fun w => H.symm _ _ _ _ (Or.inr hc)
  simp only [e]
  exact H.hasDerivAt_factor_mul hb hc hp ho hy hz

/-- The function with `z = -b w/a`, `a > 0`, where `(a + b w)^p` is defined and `p` is not an
integer: `1 - z = (a + b w)/a`. -/
theorem binomial_domain_and_pow_eq (H : Hypergeometric2F1DerivativeLaws I P F Off) (A : PowerAlgebraLaws I P) {a b B c p w : 𝕜} (ha : I.lt 0 a)
    (hp : ∀ k : ℤ, p ≠ k) (hB : ¬IsNonpositiveInteger B) (hc : c = B + 1) (hd : P.powDefined (a + b * w) p) :
    Hypergeometric2F1Domain Off (-p) B c (-(b * w * a⁻¹)) ∧
      P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
  have ha0 := (H.inv_pos a ha).2
  obtain ⟨h1, -, h2⟩ := H.split A ha hd
  have e : 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) := by field_simp; ring
  rw [e]
  refine ⟨.inl ⟨hc, hB, .inl ?_⟩, h2⟩
  have := H.off _ _ h1 hp
  rwa [← e, sub_sub_cancel] at this

/-- `∫ y'/(B ρ) (a + b w)^p` for `w' = ρ w` and `y' = B ρ y`. -/
theorem hasDerivAt_binomial_power_antiderivative (H : Hypergeometric2F1DerivativeLaws I P F Off) (A : PowerAlgebraLaws I P) {a b B c p ρ t : 𝕜} {w y : 𝕜 → 𝕜}
    (ha : I.lt 0 a) (hp : ∀ k : ℤ, p ≠ k) (hB : ¬IsNonpositiveInteger B) (hc : c = B + 1)
    (hd : P.powDefined (a + b * w t) p) (hw : HasDerivAt w (ρ * w t) t)
    (hy : HasDerivAt y (B * ρ * y t) t) :
    HasDerivAt (fun v => P.pow a p * (y v * F (-p) B c (-(b * w v * a⁻¹))))
      (B * ρ * y t * P.pow (a + b * w t) p) t := by
  obtain ⟨h1, h2⟩ := H.binomial_domain_and_pow_eq A ha hp hB hc hd
  have ho : Off (-(b * w t * a⁻¹)) := by
    have := H.off _ _ (H.split A ha hd).1 hp
    have ha0 := (H.inv_pos a ha).2
    rwa [show 1 - a⁻¹ * (a + b * w t) = -(b * w t * a⁻¹) by field_simp; ring] at this
  refine ((H.hasDerivAt_factor_mul (a := -p) (p := p) (z := fun v => -(b * w v * a⁻¹)) hB hc (by ring) ho hy
    (((hw.const_mul b).mul_const a⁻¹).fun_neg.congr_deriv (by ring))).const_mul
      (P.pow a p)).congr_deriv ?_
  rw [h2]
  ring

end Hypergeometric2F1DerivativeLaws

theorem hypergeometric2F1_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.hypergeometric2F1] := by
  simp [AllHeadsHaveMeaning, Heads.hypergeometric2F1]

theorem hypergeometric2F1_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.hypergeometric2F1] := by
  simp [AllHeadsHaveMeaning, Heads.hypergeometric2F1]

end OSR.Toolkit
