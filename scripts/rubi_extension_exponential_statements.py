"""Lean signatures for the exponential schema’s kernel instantiations.

These are statement contracts, not theorem proofs or per-row acceptance hashes.
The downvalue recipes and their parameter substitutions are checked separately.
"""

SIGNATURES = {
    'OSR.RubiExtension.Exponentials.hyperbolic_appell_holds_complex': """{E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.appellF1])
    {F a b c d e f g p q s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let P := PowerExtension.complexWithHeads E
    let k := s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sinh (d + e * v)
    let V := fun v => g * Complex.cosh (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let X := fun v => Complex.exp ((p + q) * u v)
    let ρ := -2 * (k * e)
    let β := (b * c * Complex.log F + (p + q) * (k * e)) / ρ
    ¬IsNonpositiveInteger β → P.powDefined (U t) p → P.powDefined (V t) q →
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p)) → (1 + z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun v => (P.pow (U v) p * P.pow (V v) q / (X v * P.pow (1 - z v) p * P.pow (1 + z v) q)) *
      (W v * X v / (β * ρ) * appellF1 β (-p) (-q) (z v) (-z v)))
      (W t * (P.pow (U t) p * P.pow (V t) q)) t""",
    'OSR.RubiExtension.Exponentials.hyperbolic_appell_holds_real': """{E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.appellF1])
    {F a b c d e f g p q s t : ℝ} (hF : 0 < F) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let P := PowerExtension.realWithHeads E
    let k := s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Real.sinh (d + e * v)
    let V := fun v => g * Real.cosh (d + e * v)
    let z := fun v => Real.exp (-2 * u v)
    let X := fun v => Real.exp ((p + q) * u v)
    let ρ := -2 * (k * e)
    let β := (b * c * Real.log F + (p + q) * (k * e)) / ρ
    ¬IsNonpositiveInteger β → P.powDefined (U t) p → P.powDefined (V t) q →
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (z t < 1 ∨ IsNonpositiveInteger (-p)) → (-z t < 1 ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun v => (P.pow (U v) p * P.pow (V v) q / (X v * P.pow (1 - z v) p * P.pow (1 + z v) q)) *
      (W v * X v / (β * ρ) * realAppellF1 β (-p) (-q) (z v) (-z v)))
      (W t * (P.pow (U t) p * P.pow (V t) q)) t""",
    'OSR.RubiExtension.Exponentials.hyperbolic_equal_angle_holds_complex': """{E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {F a b c d e f g n s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let k := 2 * s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sinh (d + e * v)
    let V := fun v => g * Complex.cosh (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let slope := -2 * (k * e)
    let β := (b * c * Complex.log F + n * (k * e)) / slope
    let X := fun v => Complex.exp (n * u v)
    ¬IsNonpositiveInteger β → P.powDefined (U t) n → P.powDefined (V t) n →
    P.powDefined (1 - z t) n → (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v =>
      (P.pow (U v) n * P.pow (V v) n / (X v * P.pow (1 - z v) n)) *
      (W v * X v / (β * slope) * hypergeometric2F1 (-n) β (β + 1) (z v)))
      (W t * (P.pow (U t) n * P.pow (V t) n)) t""",
    'OSR.RubiExtension.Exponentials.hyperbolic_equal_angle_holds_real': """{E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1])
    {F a b c d e f g n s t : ℝ} (hF : 0 < F) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let k := 2 * s
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Real.sinh (d + e * v)
    let V := fun v => g * Real.cosh (d + e * v)
    let z := fun v => Real.exp (-2 * u v)
    let slope := -2 * (k * e)
    let β := (b * c * Real.log F + n * (k * e)) / slope
    let X := fun v => Real.exp (n * u v)
    ¬IsNonpositiveInteger β → P.powDefined (U t) n → P.powDefined (V t) n →
    P.powDefined (1 - z t) n → (z t < 1 ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v =>
      (P.pow (U v) n * P.pow (V v) n / (X v * P.pow (1 - z v) n)) *
      (W v * X v / (β * slope) * realHypergeometric2F1 (-n) β (β + 1) (z v)))
      (W t * (P.pow (U t) n * P.pow (V t) n)) t""",
    'OSR.RubiExtension.Exponentials.matched_hyperbolic_sum_antiderivative': """[CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    (H : Hypergeometric2F1DerivativeLaws I P G Off) {a b f g n s t : 𝕜}
    (hb : b ≠ 0) (hs : s = 1 ∨ s = -1) (hn : ∀ j : ℤ, n ≠ j) :
    let A := (g + s * f) * (2 : 𝕜)⁻¹
    let B := (g - s * f) * (2 : 𝕜)⁻¹
    let β := -(n + s) / 2
    let u := fun v => s * a + (s * b) * v
    let z := fun v => sumArgument I A B (u v)
    let W := fun v => I.exp (a + b * v)
    let L := fun v => g * I.fn .cosh (a + b * v) + f * I.fn .sinh (a + b * v)
    A ≠ 0 → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    (Off (z t) ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (sumWrittenPrimitive P G W L u z n β (s * b)) (W t * P.pow (L t) n) t""",
    'OSR.RubiExtension.Exponentials.normalize_linear_angle_modes': """(L : TrigAndExpLaws I)
    {w u U V G H : 𝕜 → 𝕜} {a b t : 𝕜}
    (hV : V t = a * I.exp (u t) + b * I.exp (-u t))
    (hG : HasDerivAt G (I.exp (w t + u t) * U t) t)
    (hH : HasDerivAt H (I.exp (w t - u t) * U t) t) :
    HasDerivAt (fun x => a * G x + b * H x) (I.exp (w t) * (U t * V t)) t""",
    'OSR.RubiExtension.Exponentials.normalize_oriented_tangent_pair': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {C S W Φ : 𝕜 → 𝕜} {t n f g σ c' s' : 𝕜}
    (hC : HasDerivAt C c' t) (hS : HasDerivAt S s' t) (hC₀ : C t ≠ 0)
    (hUp : P.powDefined (f * C t) n) (hVp : P.powDefined (g * (S t * (C t)⁻¹)) n)
    (hLp : P.powDefined (σ * S t) n)
    (hΦ : HasDerivAt Φ (W t * P.pow (σ * S t) n) t) :
    HasDerivAt (fun v => (P.pow (f * C v) n * P.pow (g * (S v * (C v)⁻¹)) n) /
      P.pow (σ * S v) n * Φ v)
      (W t * (P.pow (f * C t) n * P.pow (g * (S t * (C t)⁻¹)) n)) t""",
    'OSR.RubiExtension.Exponentials.normalize_scaled_reciprocals': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {S W Φ : 𝕜 → 𝕜} {t n f g s' : 𝕜}
    (hS : HasDerivAt S s' t) (hS₀ : S t ≠ 0)
    (hUp : P.powDefined (f * S t) n) (hVp : P.powDefined (g * (S t)⁻¹) n)
    (hΦ : HasDerivAt Φ (W t) t) :
    HasDerivAt (fun v => (P.pow (f * S v) n * P.pow (g * (S v)⁻¹) n) * Φ v)
      (W t * (P.pow (f * S t) n * P.pow (g * (S t)⁻¹) n)) t""",
    'OSR.RubiExtension.Exponentials.normalize_single_angle_order': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U S C W Φ : 𝕜 → 𝕜} {t ℓs ℓc p m n a b : 𝕜}
    (hm : m = p * a) (hn : n = p * b)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hS : HasLogarithmicDerivativeAsLeftFactorAt S ℓs t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt C ℓc t)
    (hUp : P.powDefined (U t) p) (hSm : P.powDefined (S t) m) (hCn : P.powDefined (C t) n)
    (hΦ : HasDerivAt Φ (W t * (P.pow (S t) m * P.pow (C t) n)) t) :
    HasDerivAt (fun x => P.pow (U x) p / (P.pow (S x) m * P.pow (C x) n) * Φ x)
      (W t * P.pow (U t) p) t""",
    'OSR.RubiExtension.Exponentials.normalize_to_reciprocal_chart': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U W E Φ : 𝕜 → 𝕜} {t ℓ r f g p q : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hW : HasLogarithmicDerivativeAsLeftFactorAt W r t)
    (hE : HasLogarithmicDerivativeAsLeftFactorAt E r t)
    (hf : P.powDefined (f * U t) p) (hg : P.powDefined (g * (U t)⁻¹) q)
    (hR : P.powDefined (U t)⁻¹ (q - p))
    (hΦ : HasDerivAt Φ (E t * P.pow (U t)⁻¹ (q - p)) t) :
    HasDerivAt (fun x => (W x * P.pow (f * U x) p * P.pow (g * (U x)⁻¹) q /
        (E x * P.pow (U x)⁻¹ (q - p))) * Φ x)
      (W t * P.pow (f * U t) p * P.pow (g * (U t)⁻¹) q) t""",
    'OSR.RubiExtension.Exponentials.normalize_two_angle_orders': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V S C W Φ : 𝕜 → 𝕜} {t ℓs ℓc p q m n a b c d : 𝕜}
    (hm : m = p * a + q * c) (hn : n = p * b + q * d)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V (c * ℓs + d * ℓc) t)
    (hS : HasLogarithmicDerivativeAsLeftFactorAt S ℓs t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt C ℓc t)
    (hUp : P.powDefined (U t) p) (hVq : P.powDefined (V t) q)
    (hSm : P.powDefined (S t) m) (hCn : P.powDefined (C t) n)
    (hΦ : HasDerivAt Φ (W t * (P.pow (S t) m * P.pow (C t) n)) t) :
    HasDerivAt (fun x => (P.pow (U x) p * P.pow (V x) q) /
      (P.pow (S x) m * P.pow (C x) n) * Φ x) (W t * (P.pow (U t) p * P.pow (V t) q)) t""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumNegativeMode_holds_complex': """:
    rubiExtension04_07TrigSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension04_07TrigSumNegativeMode.heads .complex""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumPositiveMode_holds_complex': """:
    rubiExtension04_07TrigSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension04_07TrigSumPositiveMode.heads .complex""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumNegativeMode_holds_complex': """:
    rubiExtension06_07HyperbolicSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumNegativeMode.heads .complex""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumNegativeMode_holds_real': """:
    rubiExtension06_07HyperbolicSumNegativeMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumNegativeMode.heads .real""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumPositiveMode_holds_complex': """:
    rubiExtension06_07HyperbolicSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumPositiveMode.heads .complex""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumPositiveMode_holds_real': """:
    rubiExtension06_07HyperbolicSumPositiveMode.HoldsAntiderivativeOnWrittenDomainWithHeads
      rubiExtension06_07HyperbolicSumPositiveMode.heads .real""",
    'OSR.RubiExtension.Exponentials.signed_sum_rate_one': """(K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W L : 𝕜 → 𝕜} {g f s d e n rate t : 𝕜}
    (hs : s = 1 ∨ s = -1) (he : s * e ≠ 0) (hn : n + 1 ≠ 0)
    (hr : -2 * (s * e) = rate + n * (s * e)) (hW : HasDerivAt W (rate * W t) t)
    (hL : ∀ v, L v = ((g + f) * (2 : 𝕜)⁻¹) * I.exp (d + e * v) + ((g - f) * (2 : 𝕜)⁻¹) * I.exp (-(d + e * v))) :
    let A := (g + s * f) * (2 : 𝕜)⁻¹
    let B := (g - s * f) * (2 : 𝕜)⁻¹
    let z := fun v => sumArgument I A B (s * d + s * e * v)
    A ≠ 0 → B ≠ 0 → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    HasDerivAt (fun v => -(W v * P.pow (L v) n / (z v * P.pow (1 - z v) n)) *
      (P.pow (1 - z v) (n + 1) / ((-2 * (s * e)) * (n + 1)))) (W t * P.pow (L t) n) t""",
    'OSR.RubiExtension.Exponentials.trig_appell_holds_complex': """{E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.appellF1])
    {F a b c d e f g p q s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let P := PowerExtension.complexWithHeads E
    let k := s * Complex.I
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sin (d + e * v)
    let V := fun v => g * Complex.cos (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let X := fun v => Complex.exp ((p + q) * u v)
    let ρ := -2 * (k * e)
    let β := (b * c * Complex.log F + (p + q) * (k * e)) / ρ
    ¬IsNonpositiveInteger β → P.powDefined (U t) p → P.powDefined (V t) q →
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p)) → (1 + z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun v => (P.pow (U v) p * P.pow (V v) q / (X v * P.pow (1 - z v) p * P.pow (1 + z v) q)) *
      (W v * X v / (β * ρ) * appellF1 β (-p) (-q) (z v) (-z v)))
      (W t * (P.pow (U t) p * P.pow (V t) q)) t""",
    'OSR.RubiExtension.Exponentials.trig_equal_angle_holds_complex': """{E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {F a b c d e f g n s t : ℂ} (hF : F ≠ 0) (he : e ≠ 0) (hs : s = 1 ∨ s = -1) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let k := 2 * s * Complex.I
    let u := fun v => k * d + (k * e) * v
    let W := fun v => P.pow F (c * (a + b * v))
    let U := fun v => f * Complex.sin (d + e * v)
    let V := fun v => g * Complex.cos (d + e * v)
    let z := fun v => Complex.exp (-2 * u v)
    let slope := -2 * (k * e)
    let β := (b * c * Complex.log F + n * (k * e)) / slope
    let X := fun v => Complex.exp (n * u v)
    ¬IsNonpositiveInteger β → P.powDefined (U t) n → P.powDefined (V t) n →
    P.powDefined (1 - z t) n → (1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v =>
      (P.pow (U v) n * P.pow (V v) n / (X v * P.pow (1 - z v) n)) *
      (W v * X v / (β * slope) * hypergeometric2F1 (-n) β (β + 1) (z v)))
      (W t * (P.pow (U t) n * P.pow (V t) n)) t""",
}

DEFINITIONS = {
    'OSR.Calculus.CalculusRule.HoldsAntiderivativeOnWrittenDomain': """{𝕜 : Type} [NontriviallyNormedField 𝕜]
    (r : CalculusRule) (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (D : (String → 𝕜) → Expr → Prop) (C : (String → 𝕜) → Condition → Prop) : Prop :=
  r.shape = .antideriv ∧ ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
    (∀ᶠ w in nhds t, D (Function.update env r.x w) r.body ∧ D (Function.update env r.x w) r.result) →
      HasDerivAt (fun w => evalWithPowers I P (Function.update env r.x w) r.result)
        (evalWithPowers I P (Function.update env r.x t) r.body) t""",
    'OSR.Calculus.CalculusRule.HoldsAntiderivativeOnWrittenDomainWithHeads': """(r : CalculusRule) (hs : List HeadSemantics) : Domain → Prop
  | .real => AllHeadsHaveMeaning HeadSemantics.real hs ∧
      ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
        let I := FieldInterpretation.real.withHeadInterpretation E
        let P := PowerExtension.realWithHeads E
        r.HoldsAntiderivativeOnWrittenDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P)
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
        let I := FieldInterpretation.complex.withHeadInterpretation E
        let P := PowerExtension.complexWithHeads E
        r.HoldsAntiderivativeOnWrittenDomain I P (HasValueOffCuts I P .complex r.varyingVariables)
          (ConditionHoldsWithPrincipalValues I P .complex)
  | .boolean => False""",
    'OSR.RubiExtension.Exponentials.hyperbolicSumHeads': """: List HeadSemantics := [Heads.hypergeometric2F1]""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumNegativeMode': """:= statedSumRule false (-1)""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumNegativeMode.heads': """: List HeadSemantics := trigSumHeads""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumPositiveMode': """:= statedSumRule false 1""",
    'OSR.RubiExtension.Exponentials.rubiExtension04_07TrigSumPositiveMode.heads': """: List HeadSemantics := trigSumHeads""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumNegativeMode': """:= statedSumRule true (-1)""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumNegativeMode.heads': """: List HeadSemantics := hyperbolicSumHeads""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumPositiveMode': """:= statedSumRule true 1""",
    'OSR.RubiExtension.Exponentials.rubiExtension06_07HyperbolicSumPositiveMode.heads': """: List HeadSemantics := hyperbolicSumHeads""",
    'OSR.RubiExtension.Exponentials.statedSumRule': """(hyperbolic : Bool) (sign : ℤ) : CalculusRule :=
  let sym := if hyperbolic then "06_07Hyperbolic" else "04_07Trig"
  let mode := if sign = 1 then "PositiveMode" else "NegativeMode"
  let k := if hyperbolic then eI 1 else .head ⟨"nums1", "i"⟩ .nil
  let f := if hyperbolic then eV "f" else eMul (eNeg k) (eV "f")
  let A := eDiv (eAdd (eV "g") (eMul (eI sign) f)) (eI 2)
  let B := eDiv (eSub (eV "g") (eMul (eI sign) f)) (eI 2)
  let e := eMul (eI sign) (eMul k (eV "e"))
  let d := eMul (eI sign) (eMul k (eV "d"))
  let u := eAdd d (eMul e (eV "x"))
  let q := eMul (eNeg (eDiv B A)) (eExp (eMul (eI (-2)) u))
  let rho := eMul (eI (-2)) e
  let n := eV "n"
  let F := eV "F"
  let b := eV "b"
  let c := eV "c"
  let rate := eMul (eMul b c) (eLn F)
  let den := eAdd rate (eMul n e)
  let beta := eDiv den rho
  let W := Expr.pow F (eMul c (eAdd (eV "a") (eMul b (eV "x"))))
  let angle := eAdd (eV "d") (eMul (eV "e") (eV "x"))
  let C := Expr.app1 (if hyperbolic then .cosh else .cos) angle
  let S := Expr.app1 (if hyperbolic then .sinh else .sin) angle
  let L := Expr.pow (eAdd (eMul (eV "g") C) (eMul (eV "f") S)) n
  let E := eExp (eMul n u)
  let K := eDiv L (eMul E (Expr.pow (eSub (eI 1) q) n))
  let G := Expr.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [eNeg n, beta, eAdd beta (eI 1), q])
  { id := "integration.rubiExtension" ++ sym ++ "Sum" ++ mode
    shape := .antideriv
    x := "x"
    body := eMul W L
    result := eMul K (eMul (eDiv (eMul W E) (eMul beta rho)) G)
    conditions := [.defined (eLn F), .ne (eV "e") (eI 0), .ne A (eI 0), .ne B (eI 0),
      .or (.nint beta) (.gt beta (eI 0)), .or (.nint n) (.ge (eI 0) n)]
    independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n"]
    priority := (if hyperbolic then 206900 else 204900) + (if sign = 1 then 0 else 1)
    description := "Exponential times a power of a two-mode sum"
    provenance := ⟨.authored, []⟩ }""",
    'OSR.RubiExtension.Exponentials.sumArgument': """(I : FieldInterpretation 𝕜) (A B u : 𝕜) : 𝕜 := -(B / A) * I.exp (-2 * u)""",
    'OSR.RubiExtension.Exponentials.sumWrittenPrimitive': """(P : PowerExtension I) (G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜)
    (W L u z : 𝕜 → 𝕜) (n β e v : 𝕜) : 𝕜 :=
  (P.pow (L v) n / (I.exp (n * u v) * P.pow (1 - z v) n)) *
    (W v * I.exp (n * u v) * (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (z v))""",
    'OSR.RubiExtension.Exponentials.trigSumHeads': """: List HeadSemantics := [Heads.hypergeometric2F1, Heads.imaginaryUnit]""",
}
