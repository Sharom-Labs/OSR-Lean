module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules018To019
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a cos u)^m (b sin u)^n du` and the same with `sin` and `cos` exchanged, over ℝ: `z = cos² u` and
`1 - z = sin² u`, which is not `0` where `(b sin u)^n` is defined.  With `q = (n-1)/2 - k` for RUBI's
`k = IntPart[(n-1)/2]`, `(b sin u)^(2q) / (sin² u)^q` is constant on each interval.

Over ℂ the denominator square can lie on the cut where both input powers are defined.
The complex variants keep the closed form on the domain where this square is off the cut. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {B : Expr}
    (hRestrict : ∀ (env : String → 𝕜) (t : 𝕜),
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) B) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.body) ∧
      (∀ᶠ v in 𝓝 t, (∀ q, P.powDefined (I.sin (env "e" + env "f" * v) ^ 2) q) ∧
        Off (I.cos (env "e" + env "f" * v) ^ 2)))
    (hValue : ∀ env, evalWithPowers I P env B = evalWithPowers I P env rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.body)
    (pos : ∀ m : 𝕜, I.lt (-1) m → ¬IsNonpositiveInteger ((1 + m) * 2⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.conditions B rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.result := by
  intro env hcs t hBody
  obtain ⟨hF, hGuard⟩ := hRestrict env t hBody
  simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, hValue] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hf, -, hb, -, ⟨hk, j, hj⟩, hm⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬IsNonpositiveInteger ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (pos m)
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  subst hj
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -(j : 𝕜) with hq
  have en : 2 * q = n + ((-(2 * j + 1) : ℤ) : 𝕜) := by rw [hq]; push_cast; field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have ne2 : ∀ v, P.powDefined (b * I.sin (e + f * v)) n → I.sin (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have hAt := hGuard.self_of_nhds
  have s0 : I.cos (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, by simpa using K.int_defined b (2 * j + 1) hb⟩, hk,
    hF2.mono fun v hv => K.defined_of_eq_add_int _ hv en⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hGuard.mono fun _ hv => hv.1 _⟩,
    hGuard.mono fun _ hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (hv.1 _)⟩⟩,
    hGuard.mono fun _ hv => .inr ⟨by ring, hB, .inl hv.2⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have dc : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have d1 := K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) (p := 2 * q)
    (K.defined_of_eq_add_int _ p2 en) (dc.const_mul b)
  have d2 := K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp_div (f := fun v => I.sin (e + f * v) ^ 2) (p := q) (hAt.1 _)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (hAt.1 q)
  have h := (H.hasDerivAt_factor_mul_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := -(2 * f * I.sin (e + f * t) * (I.cos (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.sin (e + f * v)) (2 * q) * P.pow (a * I.cos (e + f * v)) (m + 1) *
      (P.pow (I.sin (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.cos (e + f * v) ^ 2) hB (by ring)
    (by ring) hAt.2 (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        (-(P.pow b (2 * j + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.cos (e + f * t) ^ 2 = I.sin (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  have e2 : P.pow (I.sin (e + f * t) ^ 2) ((n + -1) * 2⁻¹) =
      P.pow (I.sin (e + f * t) ^ 2) q * (I.sin (e + f * t) ^ 2) ^ j :=
    K.pow_eq_pow_mul_zpow j (pow_ne_zero 2 c0) (by rw [hq]; ring)
  have e3 : P.pow (b * I.sin (e + f * t)) n =
      P.pow (b * I.sin (e + f * t)) (2 * q) * (b * I.sin (e + f * t)) ^ (2 * j + 1) :=
    K.pow_eq_pow_mul_zpow _ (K.ne_zero _ _ p2) (by rw [en]; push_cast; ring)
  have e4 : P.pow b (2 * j + 1) = b ^ (2 * j + 1) := by simpa using K.pow_int b (2 * j + 1)
  rw [e1, e2, e3, e4, K.pow_add_one m (K.ne_zero _ _ p1), mul_zpow, zpow_add_one₀ c0, zpow_mul,
    zpow_ofNat]
  field_simp
  ring

theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E)
    (fun env _ hF => ⟨hF, hF.mono fun v hv => by
      simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate, DefinedWithPowers, evalWithPowers] at hv
      have h : Real.sin (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul
        ((PowerDerivativeLaws.realWithHeads E).ne_zero _ _ hv.2)
      have h1 := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have h2 := sq_pos_of_ne_zero h
      exact ⟨fun _ => .inl h2, by change Real.cos (env "e" + env "f" * v)^2 < 1; linarith⟩⟩)
    (fun _ => rfl)
    (fun m hm => not_isNonpositiveInteger_iff.2 fun k hk => by
      have h1 : -1 < m := hm
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)⟩

theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {B : Expr}
    (hRestrict : ∀ (env : String → 𝕜) (t : 𝕜),
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) B) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.body) ∧
      (∀ᶠ v in 𝓝 t, (∀ q, P.powDefined (I.cos (env "e" + env "f" * v) ^ 2) q) ∧
        Off (I.sin (env "e" + env "f" * v) ^ 2)))
    (hValue : ∀ env, evalWithPowers I P env B = evalWithPowers I P env rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.body)
    (pos : ∀ m : 𝕜, I.lt (-1) m → ¬IsNonpositiveInteger ((1 + m) * 2⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.conditions B rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.result := by
  intro env hcs t hBody
  obtain ⟨hF, hGuard⟩ := hRestrict env t hBody
  simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, hValue] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hf, -, hb, -, ⟨hk, j, hj⟩, hm⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬IsNonpositiveInteger ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (pos m)
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  subst hj
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -(j : 𝕜) with hq
  have en : 2 * q = n + ((-(2 * j + 1) : ℤ) : 𝕜) := by rw [hq]; push_cast; field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have ne2 : ∀ v, P.powDefined (b * I.cos (e + f * v)) n → I.cos (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have hAt := hGuard.self_of_nhds
  have s0 : I.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, by simpa using K.int_defined b (2 * j + 1) hb⟩, hk,
    hF2.mono fun v hv => K.defined_of_eq_add_int _ hv en⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hGuard.mono fun _ hv => hv.1 _⟩,
    hGuard.mono fun _ hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (hv.1 _)⟩⟩,
    hGuard.mono fun _ hv => .inr ⟨by ring, hB, .inl hv.2⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have d1 := K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) (p := 2 * q)
    (K.defined_of_eq_add_int _ p2 en) (dc.const_mul b)
  have d2 := K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp_div (f := fun v => I.cos (e + f * v) ^ 2) (p := q) (hAt.1 _)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (hAt.1 q)
  have h := (H.hasDerivAt_factor_mul_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := (2 * f * I.cos (e + f * t) * (I.sin (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.cos (e + f * v)) (2 * q) * P.pow (a * I.sin (e + f * v)) (m + 1) *
      (P.pow (I.cos (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.sin (e + f * v) ^ 2) hB (by ring)
    (by ring) hAt.2 (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        ((P.pow b (2 * j + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  have e2 : P.pow (I.cos (e + f * t) ^ 2) ((n + -1) * 2⁻¹) =
      P.pow (I.cos (e + f * t) ^ 2) q * (I.cos (e + f * t) ^ 2) ^ j :=
    K.pow_eq_pow_mul_zpow j (pow_ne_zero 2 c0) (by rw [hq]; ring)
  have e3 : P.pow (b * I.cos (e + f * t)) n =
      P.pow (b * I.cos (e + f * t)) (2 * q) * (b * I.cos (e + f * t)) ^ (2 * j + 1) :=
    K.pow_eq_pow_mul_zpow _ (K.ne_zero _ _ p2) (by rw [en]; push_cast; ring)
  have e4 : P.pow b (2 * j + 1) = b ^ (2 * j + 1) := by simpa using K.pow_int b (2 * j + 1)
  rw [e1, e2, e3, e4, K.pow_add_one m (K.ne_zero _ _ p1), mul_zpow, zpow_add_one₀ c0, zpow_mul,
    zpow_ofNat]
  field_simp
  ring

theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E)
    (fun env _ hF => ⟨hF, hF.mono fun v hv => by
      simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate, DefinedWithPowers, evalWithPowers] at hv
      have h : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul
        ((PowerDerivativeLaws.realWithHeads E).ne_zero _ _ hv.2)
      have h1 := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have h2 := sq_pos_of_ne_zero h
      exact ⟨fun _ => .inl h2, by change Real.sin (env "e" + env "f" * v)^2 < 1; linarith⟩⟩)
    (fun _ => rfl)
    (fun m hm => not_isNonpositiveInteger_iff.2 fun k hk => by
      have h1 : -1 < m := hm
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)⟩

/-- Keep the closed form where the square in its denominator is off the nonpositive real ray. -/
def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate with
    id := "integration.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts"
    offCutComplex := [(.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
    description := "Hypergeometric closed form off the denominator power and hypergeometric cuts" }

noncomputable def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads

private theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.conditions rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.body rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.offCutComplex := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts, List.mem_singleton] at he
  subst e
  have hcs := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hf : env "f" ≠ 0 := by simpa [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hcs
  refine ⟨.of_forall fun _ => by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff], ?_⟩
  have ev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) = Complex.sin (env "e" + env "f" * v)^2 := by
    simp [evalWithPowers, K.pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  simp only [ev]
  exact hasNonzeroDerivativeNear_sine_square (E := E) hf

/-- Instance: `a=b=f=1, e=π/4, x=0, m=n=1/2, k=0`. -/
theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.heads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate_holds_of_laws K
    (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.heads) (by simp [R, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts.heads, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (B := undefinedOnBranchCutsOf R.body R.offCutComplex) ?_
    (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) ?_
  · intro env t ht
    have h (v : ℂ) := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
        (env := Function.update env "x" v)).1
    refine ⟨ht.mono fun v hv => (h v hv).1, ht.mono fun v hv => ?_⟩
    have hx := ((h v hv).2 (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (by simp [R, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateAwayFromBranchCuts])).2
    simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hx
    refine ⟨fun _ => .inl hx, ?_⟩
    change (1 - Complex.cos (env "e" + env "f" * v)^2) ∈ Complex.slitPlane
    have hsq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * v)
    rw [show 1 - Complex.cos (env "e" + env "f" * v)^2 = Complex.sin (env "e" + env "f" * v)^2 by linear_combination -hsq]
    exact hx
  · intro m hm
    have hp := ((complex_lt_iff (-1) m).1 hm).2.2
    rw [not_isNonpositiveInteger_iff]
    intro n hn
    have h := congrArg Complex.re hn
    norm_num [Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.inv_im] at h hp
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]

/-- Keep the closed form where the square in its denominator is off the nonpositive real ray. -/
def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate with
    id := "integration.rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts"
    offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
    description := "Hypergeometric closed form off the denominator power and hypergeometric cuts" }

noncomputable def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads

private theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.conditions rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.body rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.offCutComplex := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts, List.mem_singleton] at he
  subst e
  have hcs := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hf : env "f" ≠ 0 := by simpa [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hcs
  refine ⟨.of_forall fun _ => by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff], ?_⟩
  have ev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) = Complex.cos (env "e" + env "f" * v)^2 := by
    simp [evalWithPowers, K.pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  simp only [ev]
  exact hasNonzeroDerivativeNear_cosine_square (E := E) hf

/-- Instance: `a=b=f=1, e=π/4, x=0, m=n=1/2, k=0`. -/
theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.heads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws K
    (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.heads) (by simp [R, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts.heads, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (B := undefinedOnBranchCutsOf R.body R.offCutComplex) ?_
    (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) ?_
  · intro env t ht
    have h (v : ℂ) := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
        (env := Function.update env "x" v)).1
    refine ⟨ht.mono fun v hv => (h v hv).1, ht.mono fun v hv => ?_⟩
    have hx := ((h v hv).2 (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (by simp [R, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateAwayFromBranchCuts])).2
    simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hx
    refine ⟨fun _ => .inl hx, ?_⟩
    change (1 - Complex.sin (env "e" + env "f" * v)^2) ∈ Complex.slitPlane
    have hsq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * v)
    rw [show 1 - Complex.sin (env "e" + env "f" * v)^2 = Complex.cos (env "e" + env "f" * v)^2 by linear_combination -hsq]
    exact hx
  · intro m hm
    have hp := ((complex_lt_iff (-1) m).1 hm).2.2
    rw [not_isNonpositiveInteger_iff]
    intro n hn
    have h := congrArg Complex.re hn
    norm_num [Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.inv_im] at h hp
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]

end

end OSR.Rubi
