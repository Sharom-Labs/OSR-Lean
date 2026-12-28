module
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule037XPowerTimesBinomialTimesTrinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule038XPowerTimesBinomialTimesBinomialPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Weighted power reductions at the constant coefficient -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The recurrence with only the exponent relation and the written divisors. -/
def rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, ha, hm⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_zpow_trinomial a b c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The recurrence applies at a negative integral monomial order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast,
    String.reduceEq, List.cons_append, List.nil_append]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The recurrence with only the exponent relation and the written divisors. -/
def rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:40"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, ha, hm⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_add_mul_zpow_two_mul a c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The recurrence applies at a negative integral monomial order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate, rubi01_02_03_04Rule038XPowerTimesBinomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast,
    String.reduceEq, List.cons_append, List.nil_append]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The recurrence with only the exponent relation and the written divisors. -/
def rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.int (.var "n")) (.gt (.var "f") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.conditions
      rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.body
      rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.result rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  let K := L.pow
  obtain ⟨rfl, hs0, ha, hm⟩ := hcs
  have hs : (∃ k : ℤ, n = k) ∨ I.lt 0 f := hs0.imp
    (fun ⟨k, hk⟩ => ⟨k, (I.toInt?_eq _ _).1 hk⟩) id
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hScale (v : 𝕜) (hv : P.powDefined v n) :=
    L.alg.mul_base f v n hs (S.scale f v n hs hf hv) hv
  have hfN := (hScale t hN.self_of_nhds).1
  have hF0 := L.alg.ne_zero f n hfN
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := (hX.and hN).mono fun x hx => (L.alg.add _ _ _ hx.1 (S.scale f x n hs hf hx.2)).1
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have hd := (((K.hasDerivAt_pow_div hN.self_of_nhds).const_mul b).const_add a).add
    ((K.hasDerivAt_pow_div hN2.self_of_nhds).const_mul c)
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul
    (K.hasDerivAt_comp_div hQi.self_of_nhds hd)).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * P.pow f n * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.add_apply]
  rw [(L.alg.add _ _ _ hX.self_of_nhds (S.scale f t n hs hf hN.self_of_nhds)).2,
    (hScale t hN.self_of_nhds).2,
    K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : P.pow t (2 * n) = P.pow t n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int t n 2 hN.self_of_nhds).2
  generalize P.pow (f * t) m = U, P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize P.pow t n = T, P.pow f n = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale_holds_real : rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale_holds_complex : rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex

/-- A positive scale permits a fractional monomial order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionWithCompatibleScale, rubi01_02_03_04Rule037XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
