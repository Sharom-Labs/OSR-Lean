module

public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # A derivative for the centered quadratic–affine product

Under the common and centered root equations, the logarithmic derivative of
the quadratic is twice that of the affine factor. Keep the two powers in
their original readings; combining them across a branch cut is unnecessary.
-/

namespace OSR.Toolkit.CenteredPowerPrimitive

open OSR.Calculus OSR.FractionalPower Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev m := v "m"
abbrev p := v "p"
abbrev x := v "x"
abbrev affine := add d (mul e x)
abbrev quad := add (add a (mul b x)) (mul c (.pow x (z 2)))
abbrev order := add (add m (mul (z 2) p)) (z 1)
abbrev rootTest : Condition := .eq (add (add (mul c (.pow d (z 2))) (mul (mul (mul (z (-1)) b) d) e)) (mul a (.pow e (z 2)))) (z 0)
abbrev aligned : Expr := add (mul b e) (mul (mul (z (-2)) c) d)
abbrev body := mul (.pow affine m) (.pow quad p)
abbrev primitive := mul (.pow (mul e order) (z (-1))) (mul (.pow affine (add m (z 1))) (.pow quad p))
abbrev cs : List Condition := [rootTest, .eq aligned (z 0), .ne (mul e order) (z 0)]

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Differentiate the centered product without introducing a coefficient-root expression. -/
theorem power_deriv (K : PowerDerivativeLaws I P) {a b c d e m p t : 𝕜}
    (he : e ≠ 0) (hr : c*d^2 - b*d*e + a*e^2 = 0) (hc : b*e - 2*c*d = 0)
    (ha : P.powDefined (d+e*t) m) (hq : P.powDefined (a+b*t+c*t^2) p) :
    HasDerivAt (fun w => P.pow (d+e*w) m * P.pow (a+b*w+c*w^2) p)
      ((m+2*p)*e*(P.pow (d+e*t) m * P.pow (a+b*t+c*t^2) p)/(d+e*t)) t := by
  have hA : HasDerivAt (fun w : 𝕜 => d+e*w) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have hQ := hasDerivAt_trinomial a b c t
  have hA₀ := K.ne_zero _ _ ha
  have hQ₀ := K.ne_zero _ _ hq
  have h := (K.hasDerivAt_comp_div (f := fun w => d+e*w) ha hA).mul (K.hasDerivAt_comp_div (f := fun w => a+b*w+c*w^2) hq hQ)
  refine h.congr_deriv ?_
  have hRate : (b+2*c*t)*(d+e*t) = 2*e*(a+b*t+c*t^2) := by
    apply mul_left_cancel₀ he
    linear_combination -2*hr - (d+e*t)*hc
  have hDiv : (b+2*c*t)/(a+b*t+c*t^2) = 2*e/(d+e*t) :=
    (div_eq_div_iff hQ₀ hA₀).2 hRate
  simp only [mul_div_assoc, hDiv]
  ring

/-- The nonresonant centered chart needs no nonzero degree, intercept, or exponent guard. -/
theorem holds (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" cs body primitive := by
  intro env hc t ht
  have hc := L.allConditionsHold_of_conditions hc
  simp [cs, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  let A := fun w => env "d" + env "e" * w
  let Q := fun w => env "a" + env "b" * w + env "c" * w ^ 2
  let M := env "m"
  let N := env "p"
  let J := env "e" * (M + 2 * N + 1)
  have he : env "e" ≠ 0 := hc.2.2.1
  have hj : J ≠ 0 := mul_ne_zero he hc.2.2.2
  have hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hc.1
  have hcenter : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by linear_combination hc.2.1
  have hdomain : ∀ w, DefinedWithPowers I P (Function.update env "x" w) body →
      P.powDefined (A w) M ∧ P.powDefined (Q w) N := by
    intro w h
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    exact ⟨by simpa [A, M, exprValue, Function.update] using h.1.2.2,
      by simpa [Q, N, exprValue, Function.update] using h.2.2.2⟩
  refine ⟨ht.mono (fun w h => ?_), ?_⟩
  · obtain ⟨ha, hq⟩ := hdomain w h
    have ha' := L.pow.defined_add_one ha
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [TermIsDefined, exprValue, Expr.closed, Function.update, A, Q, M, N, ha', hq, hj, hc.2.2]
  · obtain ⟨ha, hq⟩ := hdomain t ht.self_of_nhds
    have ha' := L.pow.defined_add_one ha
    have dd := (power_deriv L.pow he hr hcenter ha' hq).const_mul J⁻¹
    have hA₀ := L.pow.ne_zero _ _ ha
    rw [L.pow.pow_add_one M hA₀] at dd
    simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    convert dd using 1
    · funext w
      simp [exprValue, Function.update, A, Q, M, N, J]
    · simp [exprValue, Function.update, A, Q, M, N, J] at hA₀ hj ⊢
      field_simp [hA₀, he, hc.2.2.2]
      ring

/-- At the resonant order a logarithm contributes the missing derivative. -/
theorem log_deriv {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e m p t : 𝕜} {log : 𝕜 → 𝕜}
    (he : e ≠ 0) (hroot : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (hcenter : b * e - 2 * c * d = 0) (horder : m + 2 * p + 1 = 0)
    (hm : P.powDefined (d + e * t) m) (hp : P.powDefined (a + b * t + c * t ^ 2) p)
    (hg : HasDerivAt log (d + e * t)⁻¹ (d + e * t)) :
    HasDerivAt (fun v => (d + e * v) * e⁻¹ *
        (P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) p) * log (d + e * v))
      (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) t := by
  have hf := power_deriv K he hroot hcenter hm hp
  have hl : HasDerivAt (fun v : 𝕜 => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  apply (((hl.mul_const e⁻¹).mul hf).mul (hg.comp t hl)).congr_deriv
  have hn := K.ne_zero _ _ hm
  change (e * e⁻¹ * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) +
    (d + e * t) * e⁻¹ * ((m + 2 * p) * e *
      (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) / (d + e * t))) * log (d + e * t) +
    ((d + e * t) * e⁻¹ * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p)) * ((d + e * t)⁻¹ * e) = _
  generalize P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p = u
  generalize d + e * t = w at hn ⊢
  have hJ : m + 2 * p = -1 := eq_neg_of_add_eq_zero_left horder
  rw [hJ]
  field_simp
  ring

abbrev logConditions : List Condition := [rootTest, .eq aligned (z 0), .ne e (z 0), .eq order (z 0)]
abbrev logCoefficient := mul (mul affine (.pow e (z (-1)))) body
abbrev realPrimitive := mul logCoefficient (.app1 .ln (.app1 .abs affine))

/-- The real resonant case uses `log |d+e*x|` on both signs of the affine argument. -/
theorem holds_real_log :
    AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      logConditions body realPrimitive := by
  let L := InterpretationLaws.real
  intro env hc t ht
  have hc := L.allConditionsHold_of_conditions hc
  simp [logConditions, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have he : env "e" ≠ 0 := hc.2.2.1
  have hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hc.1
  have ha : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by linear_combination hc.2.1
  have hsource w (h : DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" w) body) :
      PowerExtension.real.powDefined (env "d" + env "e" * w) (env "m") ∧
      PowerExtension.real.powDefined (env "a" + env "b" * w + env "c" * w^2) (env "p") := by
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    exact ⟨by simpa [exprValue, Function.update] using h.1.2.2,
      by simpa [exprValue, Function.update] using h.2.2.2⟩
  refine ⟨ht.mono (fun w hw => ?_), ?_⟩
  · obtain ⟨hA, hQ⟩ := hsource w hw
    have hn := L.pow.ne_zero _ _ hA
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [TermIsDefined, exprValue, Expr.closed, Function.update, hA, hQ, he, FieldInterpretation.real, hn]
  · obtain ⟨hA, hQ⟩ := hsource t ht.self_of_nhds
    have hd := log_deriv L.pow he hr ha hc.2.2.2 hA hQ (Real.hasDerivAt_log (L.pow.ne_zero _ _ hA))
    simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue, Function.update, FieldInterpretation.real, Real.log_abs] using hd

/-- A zero affine exponent removes the affine factor from the residual integral.
Even here the theorem starts on the domain of the unchanged source. -/
theorem drop_zero_order (L : InterpretationLaws I P) {A H : Expr} :
    ReductionHoldsForAllExponents I P "x" [.eq m (z 0)] (mul (.pow A m) H)
      (v "I1") [("I1", H)] := by
  intro env hc t ht
  have hm : env "m" = 0 := by simpa [evalWithPowers] using (hc (.eq m (z 0)) (by simp)).2.2
  have hp0 (u : 𝕜) : P.pow u 0 = 1 := by simpa using L.pow.pow_int u 0
  simp only [List.mem_singleton, forall_eq]
  refine ⟨ht.mono fun _ hv => hv.2, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp [DefinedWithPowers]
  · simpa [evalWithPowers, assignmentWithIntegralValues, Function.update, hm, hp0] using hΦ

end OSR.Toolkit.CenteredPowerPrimitive
