module
public import OSR.FractionalPower.Toolkit
public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.SignCalc
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ErrorFunctions

@[expose] public section
noncomputable section

/-! # Laws of the error functions and the Fresnel integrals, for both domains

A rule's proof uses these laws, the power laws (`PowerDerivativeLaws`), and the elementary functions
(`TrigAndExpLaws`) in any interpretation; the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `I` reads the head `s` as an entire function `G` with `G' = g`. -/
structure HeadIsEntireFunction (I : FieldInterpretation 𝕜) (s : OpenMathSymbol) (G g : 𝕜 → 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = G z
  dom : ∀ z, I.ext.headDefined s [z]
  deriv : ∀ z, HasDerivAt G (g z) z

theorem HeadIsEntireFunction.comp {s : OpenMathSymbol} {G g u : 𝕜 → 𝕜} {u' t : 𝕜} (H : HeadIsEntireFunction I s G g)
    (hu : HasDerivAt u u' t) : HasDerivAt (fun v => G (u v)) (g (u t) * u') t :=
  (H.deriv (u t)).comp t hu

/-- `Erf`, with `Erf' z = 2/√π e^(-z²)`. -/
abbrev ErfHeadHasItsMeaning (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  HeadIsEntireFunction I ⟨"rubi1", "Erf"⟩ G fun z => 2 * (I.root I.pi 2)⁻¹ * (I.exp (z ^ 2))⁻¹
/-- `Erfc = 1 - Erf`. -/
abbrev ErfcHeadHasItsMeaning (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  HeadIsEntireFunction I ⟨"rubi1", "Erfc"⟩ G fun z => -(2 * (I.root I.pi 2)⁻¹ * (I.exp (z ^ 2))⁻¹)
/-- `Erfi`, with `Erfi' z = 2/√π e^(z²)`. -/
abbrev ErfiHeadHasItsMeaning (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  HeadIsEntireFunction I ⟨"rubi1", "Erfi"⟩ G fun z => 2 * (I.root I.pi 2)⁻¹ * I.exp (z ^ 2)
/-- `FresnelS`, with `FresnelS' z = sin (π z²/2)`. -/
abbrev FresnelSHeadHasItsMeaning (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  HeadIsEntireFunction I ⟨"rubi1", "FresnelS"⟩ G fun z => I.sin (I.pi * 2⁻¹ * z ^ 2)
/-- `FresnelC`, with `FresnelC' z = cos (π z²/2)`. -/
abbrev FresnelCHeadHasItsMeaning (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  HeadIsEntireFunction I ⟨"rubi1", "FresnelC"⟩ G fun z => I.cos (I.pi * 2⁻¹ * z ^ 2)

theorem mul_div_two_eq_mul_inv_two_mul (a b : 𝕜) : a * b / 2 = a * 2⁻¹ * b := by ring

theorem two_div_mul_eq_two_mul_inv_mul_inv {r a b : 𝕜} (h : b = a⁻¹) : 2 / r * b = 2 * r⁻¹ * a⁻¹ := by
  rw [h, div_eq_mul_inv]

section

variable {l : List HeadSemantics}

theorem ErfHeadHasItsMeaning.real {E : HeadInterpretation ℝ} (hl : Heads.erf ∈ l) (hE : E.Admits HeadSemantics.real l) :
    ErfHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) Heads.realErf := by
  have h := hE Heads.erf hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfDerivativeLaws.real E).erf_deriv z).congr_deriv (two_div_mul_eq_two_mul_inv_mul_inv (Real.exp_neg _))⟩

theorem ErfHeadHasItsMeaning.complex {E : HeadInterpretation ℂ} (hl : Heads.erf ∈ l) (hE : E.Admits HeadSemantics.complex l) :
    ErfHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexErf := by
  have h := hE Heads.erf hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfDerivativeLaws.complex E).erf_deriv z).congr_deriv (two_div_mul_eq_two_mul_inv_mul_inv (Complex.exp_neg _))⟩

theorem ErfcHeadHasItsMeaning.real {E : HeadInterpretation ℝ} (hl : Heads.erfc ∈ l) (hE : E.Admits HeadSemantics.real l) :
    ErfcHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) Heads.realErfc := by
  have h := hE Heads.erfc hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfc] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (((ErfDerivativeLaws.real E).erf_deriv z).const_sub 1).congr_deriv
      (congrArg Neg.neg (two_div_mul_eq_two_mul_inv_mul_inv (Real.exp_neg _)))⟩

theorem ErfcHeadHasItsMeaning.complex {E : HeadInterpretation ℂ} (hl : Heads.erfc ∈ l) (hE : E.Admits HeadSemantics.complex l) :
    ErfcHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexErfc := by
  have h := hE Heads.erfc hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfc] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (((ErfDerivativeLaws.complex E).erf_deriv z).const_sub 1).congr_deriv
      (congrArg Neg.neg (two_div_mul_eq_two_mul_inv_mul_inv (Complex.exp_neg _)))⟩

theorem ErfiHeadHasItsMeaning.real {E : HeadInterpretation ℝ} (hl : Heads.erfi ∈ l) (hE : E.Admits HeadSemantics.real l) :
    ErfiHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) Heads.realErfi := by
  have h := hE Heads.erfi hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfDerivativeLaws.real E).erfi_deriv z).congr_deriv (by rw [div_eq_mul_inv])⟩

theorem ErfiHeadHasItsMeaning.complex {E : HeadInterpretation ℂ} (hl : Heads.erfi ∈ l) (hE : E.Admits HeadSemantics.complex l) :
    ErfiHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexErfi := by
  have h := hE Heads.erfi hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfDerivativeLaws.complex E).erfi_deriv z).congr_deriv (by rw [div_eq_mul_inv])⟩

theorem FresnelSHeadHasItsMeaning.real {E : HeadInterpretation ℝ} (hl : Heads.fresnelS ∈ l) (hE : E.Admits HeadSemantics.real l) :
    FresnelSHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) Heads.realFresnelS := by
  have h := hE Heads.fresnelS hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.fresnelS] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_realFresnelS z).congr_deriv (congrArg Real.sin (mul_div_two_eq_mul_inv_two_mul _ _))⟩

theorem FresnelSHeadHasItsMeaning.complex {E : HeadInterpretation ℂ} (hl : Heads.fresnelS ∈ l)
    (hE : E.Admits HeadSemantics.complex l) :
    FresnelSHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexFresnelS := by
  have h := hE Heads.fresnelS hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.fresnelS] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_complexFresnelS z).congr_deriv (congrArg Complex.sin (mul_div_two_eq_mul_inv_two_mul _ _))⟩

theorem FresnelCHeadHasItsMeaning.real {E : HeadInterpretation ℝ} (hl : Heads.fresnelC ∈ l) (hE : E.Admits HeadSemantics.real l) :
    FresnelCHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) Heads.realFresnelC := by
  have h := hE Heads.fresnelC hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.fresnelC] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_realFresnelC z).congr_deriv (congrArg Real.cos (mul_div_two_eq_mul_inv_two_mul _ _))⟩

theorem FresnelCHeadHasItsMeaning.complex {E : HeadInterpretation ℂ} (hl : Heads.fresnelC ∈ l)
    (hE : E.Admits HeadSemantics.complex l) :
    FresnelCHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexFresnelC := by
  have h := hE Heads.fresnelC hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.fresnelC] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_complexFresnelC z).congr_deriv (congrArg Complex.cos (mul_div_two_eq_mul_inv_two_mul _ _))⟩

end

theorem pow_four_of_powerDerivativeLaws (K : PowerDerivativeLaws I P) (u : 𝕜) : P.pow u 4 = u ^ 4 := by
  have := K.pow_int u 4
  simpa using this

theorem imaginaryUnit_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.imaginaryUnit ∈ l)
    (hE : E.Admits HeadSemantics.complex l) :
    E.head ⟨"nums1", "i"⟩ [] = Complex.I ∧ E.headDefined ⟨"nums1", "i"⟩ [] := by
  have h := hE Heads.imaginaryUnit hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h
  exact ⟨(h []).1, (h []).2.2 rfl⟩

/-- `d² = q² b⁴` is `d = ±q b²`. -/
theorem eq_or_eq_neg_of_sq_eq_sq_mul_pow_four {q b d : 𝕜} (h : d ^ 2 = q ^ 2 * b ^ 4) :
    d = q * b ^ 2 ∨ d = -(q * b ^ 2) :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by ring))

/-- `S(b x)' = ε b sin (d x²)` with `ε = ±1`, for `d² = π² b⁴/4`. -/
theorem exists_sign_hasDerivAt_fresnelS_mul (S : SignSymmetryLaws I) [CharZero 𝕜] {G : 𝕜 → 𝕜} (hG : FresnelSHeadHasItsMeaning I G)
    {b d t : 𝕜} (hd : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4) (hb : b ≠ 0) :
    ∃ ε : 𝕜, (ε = 1 ∨ ε = -1) ∧ I.pi = 2 * ε * d * (b ^ 2)⁻¹ ∧
      HasDerivAt (fun v => G (b * v)) (ε * I.sin (d * t ^ 2) * b) t := by
  rcases eq_or_eq_neg_of_sq_eq_sq_mul_pow_four (q := I.pi * 2⁻¹) (b := b) (hd.trans (by ring)) with e | e
  · refine ⟨1, .inl rfl, by rw [e]; field_simp, (hG.comp hasDerivAt_const_mul_self).congr_deriv ?_⟩
    rw [one_mul, e, show I.pi * 2⁻¹ * b ^ 2 * t ^ 2 = I.pi * 2⁻¹ * (b * t) ^ 2 by ring]
  · refine ⟨-1, .inr rfl, by rw [e]; field_simp, (hG.comp hasDerivAt_const_mul_self).congr_deriv ?_⟩
    rw [e, show -(I.pi * 2⁻¹ * b ^ 2) * t ^ 2 = -(I.pi * 2⁻¹ * (b * t) ^ 2) by ring, S.sin_neg]
    ring

/-- `C(b x)' = b cos (d x²)`, for `d² = π² b⁴/4`; `ε = ±1` is the sign of `d/(π b²)`. -/
theorem exists_sign_hasDerivAt_fresnelC_mul (S : SignSymmetryLaws I) [CharZero 𝕜] {G : 𝕜 → 𝕜} (hG : FresnelCHeadHasItsMeaning I G)
    {b d t : 𝕜} (hd : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4) (hb : b ≠ 0) :
    ∃ ε : 𝕜, (ε = 1 ∨ ε = -1) ∧ I.pi = 2 * ε * d * (b ^ 2)⁻¹ ∧
      HasDerivAt (fun v => G (b * v)) (I.cos (d * t ^ 2) * b) t := by
  rcases eq_or_eq_neg_of_sq_eq_sq_mul_pow_four (q := I.pi * 2⁻¹) (b := b) (hd.trans (by ring)) with e | e
  · refine ⟨1, .inl rfl, by rw [e]; field_simp, (hG.comp hasDerivAt_const_mul_self).congr_deriv ?_⟩
    rw [e, show I.pi * 2⁻¹ * b ^ 2 * t ^ 2 = I.pi * 2⁻¹ * (b * t) ^ 2 by ring]
  · refine ⟨-1, .inr rfl, by rw [e]; field_simp, (hG.comp hasDerivAt_const_mul_self).congr_deriv ?_⟩
    rw [e, show -(I.pi * 2⁻¹ * b ^ 2) * t ^ 2 = -(I.pi * 2⁻¹ * (b * t) ^ 2) by ring, S.cos_neg]

theorem complex_sin_exp (u : ℂ) : Complex.sin u =
    Complex.I * 2⁻¹ * (Complex.exp (-(Complex.I * u)) - Complex.exp (Complex.I * u)) := by
  rw [Complex.sin, neg_mul, mul_comm u]; ring

theorem complex_cos_exp (u : ℂ) : Complex.cos u =
    2⁻¹ * (Complex.exp (-(Complex.I * u)) + Complex.exp (Complex.I * u)) := by
  rw [Complex.cos, neg_mul, mul_comm u]; ring

/-- A function on ℂ with derivative 0 and a zero vanishes. -/
theorem eq_of_hasDerivAt_eq_of_eq_zero {f g f' : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hg : ∀ z, HasDerivAt g (f' z) z) (h0 : f 0 = g 0) (z : ℂ) : f z = g z := by
  have h := is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := fun v => f v - g v)
    (fun v => ((hf v).sub (hg v)).differentiableAt)
    (fun v => (((hf v).fun_sub (hg v)).congr_deriv (sub_self _)).deriv) z 0
  simpa [h0, sub_eq_zero] using h

section

variable (E : HeadInterpretation ℂ)

/-- `e^(-(√π/2 (1 ± i) z)²) = e^(∓ iπz²/2)`, times the constants. -/
theorem hasDerivAt_complexErf_sqrt_pi_mul {s : ℂ} (z : ℂ) :
    HasDerivAt (fun v => Heads.complexErf ((FieldInterpretation.complex.withHeadInterpretation E).root
        (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * s * v))
      (s * Complex.exp (-(Real.pi * 4⁻¹ * s ^ 2 * z ^ 2))) z := by
  have S := SignSymmetryLaws.complex E
  have h := (((ErfDerivativeLaws.complex E).erf_deriv _).comp z (hasDerivAt_const_mul_self
    (b := (FieldInterpretation.complex.withHeadInterpretation E).root (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * s) (t := z)))
  refine h.congr_deriv ?_
  have h1 := S.rootPi_ne
  rw [show -((FieldInterpretation.complex.withHeadInterpretation E).root (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * s * z) ^ 2 =
    -(Real.pi * 4⁻¹ * s ^ 2 * z ^ 2) by
      rw [mul_pow, mul_pow, mul_pow, S.rootPi_sq]
      change -((Real.pi : ℂ) * _ * _ * _) = _
      ring]
  field_simp
  rfl

theorem complexFresnelS_erf (z : ℂ) : Heads.complexFresnelS z =
    (1 + Complex.I) * 4⁻¹ * Heads.complexErf ((FieldInterpretation.complex.withHeadInterpretation E).root
        (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * (1 + Complex.I) * z) +
      (1 + -Complex.I) * 4⁻¹ * Heads.complexErf ((FieldInterpretation.complex.withHeadInterpretation E).root
        (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * (1 + -Complex.I) * z) := by
  refine eq_of_hasDerivAt_eq_of_eq_zero (g := fun z => _ * Heads.complexErf _ + _ * Heads.complexErf _)
    Heads.hasDerivAt_complexFresnelS (fun z => (((hasDerivAt_complexErf_sqrt_pi_mul E z).const_mul _).fun_add
      ((hasDerivAt_complexErf_sqrt_pi_mul E z).const_mul _)).congr_deriv ?_) ?_ z
  · have hI := Complex.I_sq
    rw [complex_sin_exp, show -((Real.pi : ℂ) * 4⁻¹ * (1 + Complex.I) ^ 2 * z ^ 2) =
        -(Complex.I * (Real.pi * z ^ 2 / 2)) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI,
      show -((Real.pi : ℂ) * 4⁻¹ * (1 + -Complex.I) ^ 2 * z ^ 2) =
        Complex.I * (Real.pi * z ^ 2 / 2) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI]
    generalize Complex.exp _ = x
    generalize Complex.exp _ = y
    linear_combination (x + y) * 4⁻¹ * hI
  · simp [Heads.complexFresnelS, Heads.complexErf, ThirdParty.LeanDLMF.primitive]

theorem complexFresnelC_erf (z : ℂ) : Heads.complexFresnelC z =
    (1 + -Complex.I) * 4⁻¹ * Heads.complexErf ((FieldInterpretation.complex.withHeadInterpretation E).root
        (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * (1 + Complex.I) * z) +
      (1 + Complex.I) * 4⁻¹ * Heads.complexErf ((FieldInterpretation.complex.withHeadInterpretation E).root
        (FieldInterpretation.complex.withHeadInterpretation E).pi 2 * 2⁻¹ * (1 + -Complex.I) * z) := by
  refine eq_of_hasDerivAt_eq_of_eq_zero (g := fun z => _ * Heads.complexErf _ + _ * Heads.complexErf _)
    Heads.hasDerivAt_complexFresnelC (fun z => (((hasDerivAt_complexErf_sqrt_pi_mul E z).const_mul _).fun_add
      ((hasDerivAt_complexErf_sqrt_pi_mul E z).const_mul _)).congr_deriv ?_) ?_ z
  · have hI := Complex.I_sq
    rw [complex_cos_exp, show -((Real.pi : ℂ) * 4⁻¹ * (1 + Complex.I) ^ 2 * z ^ 2) =
        -(Complex.I * (Real.pi * z ^ 2 / 2)) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI,
      show -((Real.pi : ℂ) * 4⁻¹ * (1 + -Complex.I) ^ 2 * z ^ 2) =
        Complex.I * (Real.pi * z ^ 2 / 2) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI]
    generalize Complex.exp _ = x
    generalize Complex.exp _ = y
    linear_combination -(x + y) * 4⁻¹ * hI
  · simp [Heads.complexFresnelC, Heads.complexErf, ThirdParty.LeanDLMF.primitive]

end

end OSR.Toolkit
