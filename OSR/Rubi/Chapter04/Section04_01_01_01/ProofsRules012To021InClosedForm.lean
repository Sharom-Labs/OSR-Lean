module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules012To021
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b sin u)^n dx` for `a² = b²` and `a > 0`: with `z = (1 - b sin u/a)/2`,
`1 - z = (a + b sin u)/(2 a)` and `cos² u = 4 z (1 - z)`.

`∫ (b sin u)^n dx` over ℝ, away from `cos u = 0`: with `z = sin² u`, `√(1 - z) = √(cos² u)` is
`± cos u`.  Over ℂ `cos² u` can be on the cut of the root. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi04_01_01_01Rule012SinPowerClosedForm_excluded_points_isolated [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (C : TrigAndExpLaws I) (R : EllipticRadicandLaws I P)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    {B : Expr}
    (hRestrict : ∀ (env : String → 𝕜) (t : 𝕜),
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) B) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_01_01_01Rule012SinPowerClosedForm.body) ∧
      (∀ᶠ v in 𝓝 t, let u := env "c" + env "d" * v;
        I.cos u ≠ 0 ∧ I.rootDefined (I.cos u ^ 2) 2 ∧ Off (I.sin u ^ 2)))
    (hValue : ∀ env, evalWithPowers I P env B = evalWithPowers I P env rubi04_01_01_01Rule012SinPowerClosedForm.body) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_01Rule012SinPowerClosedForm.conditions rubi04_01_01_01Rule012SinPowerClosedForm.body rubi04_01_01_01Rule012SinPowerClosedForm.excluded ∧
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule012SinPowerClosedForm.conditions B
      rubi04_01_01_01Rule012SinPowerClosedForm.result := by
  have cd : ∀ c d t : 𝕜, HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    fun c d t => (C.cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  refine ⟨fun env hcs t _ e he => ?_, ?_⟩
  · simp [rubi04_01_01_01Rule012SinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and, Function.update_self,
      Function.update_of_ne (show "c" ≠ "x" by decide),
      Function.update_of_ne (show "d" ≠ "x" by decide)]
    have h := cd (env "c") (env "d") t
    by_cases h0 : I.cos (env "c" + env "d" * t) = 0
    · refine h.eventually_ne (mul_ne_zero (neg_ne_zero.2 fun hs => ?_) hcs.2.2.1)
      have := C.sq (env "c" + env "d" * t)
      rw [h0, hs] at this
      simp at this
    · exact nhdsWithin_le_nhds (h.continuousAt.eventually_ne h0)
  intro env hcs t hBody
  obtain ⟨hF1, hGuard⟩ := hRestrict env t hBody
  simp [rubi04_01_01_01Rule012SinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, hValue] at hcs hF1 ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hn, hb, hd, -⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬IsNonpositiveInteger ((n + 1) * 2⁻¹) := not_isNonpositiveInteger_iff.2 fun m h => hn (-(4 * m) - 2) (by
    push_cast; field_simp at h; linear_combination 2 * h)
  have hn1 : n + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  have p1 := hF1.self_of_nhds
  have hAt := hGuard.self_of_nhds
  have c0 := hAt.1
  have s0 : I.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  have rn : ∀ u, I.cos u ≠ 0 → I.rootDefined (I.cos u ^ 2) 2 → I.root (I.cos u ^ 2) 2 ≠ 0 := fun u hu hr =>
    R.root_ne_zero hr (pow_ne_zero 2 hu)
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, hGuard.mono fun _ hv => hv.2.1,
    hGuard.mono fun _ hv => .inl ⟨⟨⟨hb, hd⟩, hn1⟩, rn _ hv.1 hv.2.1⟩⟩,
    hGuard.mono fun _ hv => .inl ⟨by ring, hB, .inl hv.2.2⟩⟩, ?_⟩
  have ds : HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * t) * d) t :=
    (C.sin _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  have dc := cd c d t
  have r0 := rn _ c0 hAt.2.1
  have r2 := R.sq _ hAt.2.1
  have dr := (rd _ hAt.2.1 (pow_ne_zero 2 c0)).comp t (dc.fun_pow 2)
  have d1 := K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v)) (p := n + 1)
    (K.defined_add_one p1) (ds.const_mul b)
  have e1 : 1 - I.sin (c + d * t) ^ 2 = I.cos (c + d * t) ^ 2 := by
    linear_combination -(C.sq (c + d * t))
  have e2 : P.pow (I.cos (c + d * t) ^ 2) (-2⁻¹) * I.root (I.cos (c + d * t) ^ 2) 2 = 1 := by
    have wr := hAt.2.1
    have w0 := pow_ne_zero 2 c0
    have h1 := (A.mul_int _ 4⁻¹ 2 (R.defined _ _ wr w0)).2
    have h4 : (4 : 𝕜)⁻¹ * ((2 : ℤ) : 𝕜) = 2⁻¹ := by norm_num
    rw [h4] at h1
    have h3 : I.root (I.cos (c + d * t) ^ 2) 2 = P.pow (I.cos (c + d * t) ^ 2) 2⁻¹ := by
      rw [R.root_sq _ wr w0, h1]
      norm_cast
    rw [h3, ← (A.add _ _ _ (R.defined _ _ wr w0) (R.defined _ _ wr w0)).2, neg_add_cancel]
    simpa using K.pow_int (I.cos (c + d * t) ^ 2) 0
  simp only [Function.comp_def] at dr
  have h := (H.hasDerivAt_factor_mul (a := 2⁻¹) (b := (n + 1) * 2⁻¹) (c := (n + 3) * 2⁻¹) (p := -2⁻¹)
    (ρ := 2 * d * I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)
    (y := fun v => P.pow (b * I.sin (c + d * v)) (n + 1) *
      (I.cos (c + d * v) * (I.root (I.cos (c + d * v) ^ 2) 2)⁻¹))
    (z := fun v => I.sin (c + d * v) ^ 2) hB (by ring) rfl hAt.2.2
    ((d1.fun_mul (dc.fun_mul (dr.fun_inv r0))).congr_deriv (by
      push_cast
      field_simp
      generalize I.root (I.cos (c + d * t) ^ 2) 2 = r at *
      linear_combination -(P.pow (b * I.sin (c + d * t)) (n + 1) * I.sin (c + d * t) ^ 2) * r2)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).mul_const
        ((n + 1)⁻¹ * (d⁻¹ * b⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, K.pow_add_one n (K.ne_zero _ _ p1)]
  generalize P.pow (I.cos (c + d * t) ^ 2) (-2⁻¹) = X at *
  generalize I.root (I.cos (c + d * t) ^ 2) 2 = r at *
  have hX : X = r⁻¹ := eq_inv_of_mul_eq_one_left e2
  rw [hX]
  field_simp
  rw [r2]
  ring

theorem rubi04_01_01_01Rule012SinPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule012SinPowerClosedForm.heads rubi04_01_01_01Rule012SinPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule012SinPowerClosedForm_excluded_points_isolated (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_01_01Rule012SinPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E) (EllipticRadicandLaws.real E)
    (InverseFunctionDerivativeLaws.real.root)
    (B := undefinedAtZerosOf rubi04_01_01_01Rule012SinPowerClosedForm.body rubi04_01_01_01Rule012SinPowerClosedForm.excluded)
    (fun env _ hF => by
      have hBody := hF.mono fun v hv => (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hv |>.1
      simp [rubi04_01_01_01Rule012SinPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers] at hF
      exact ⟨hBody, hF.2.mono fun v hv => by
        let u := env "c" + env "d" * v
        have hc : Real.cos u ≠ 0 := hv
        have hsq := sq_pos_of_ne_zero hc
        refine ⟨hc, ⟨intValue?_two_real, hsq.le⟩, ?_⟩
        change Real.sin u ^ 2 < 1
        linarith [Real.sin_sq_add_cos_sq u]⟩)
    (fun env => evalWithPowers_excludedExpressionsNonzero _ _ env _ _)⟩

/-- Keep the closed form where the square in its denominator is off the nonpositive real ray, including zero. -/
def rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_01_01Rule012SinPowerClosedForm with
    id := "integration.rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts"
    excluded := []
    offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
    description := "Hypergeometric closed form off the square-root and hypergeometric cuts" }

noncomputable def rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_01_01Rule012SinPowerClosedForm.heads

private theorem rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.conditions rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.offCutComplex := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts, List.mem_singleton] at he
  subst e
  have hcs := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hf : env "d" ≠ 0 := by simpa [rubi04_01_01_01Rule012SinPowerClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hcs
  refine ⟨.of_forall fun _ => by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff], ?_⟩
  have ev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) = Complex.cos (env "c" + env "d" * v)^2 := by
    simp [evalWithPowers, K.pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  simp only [ev]
  exact hasNonzeroDerivativeNear_cosine_square (E := E) hf

/-- Instance: `b=d=1, c=π/4, x=0, n=1/3`. -/
theorem rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.heads rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine And.right (rubi04_01_01_01Rule012SinPowerClosedForm_excluded_points_isolated K
    (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.heads) (by simp [R, rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts.heads, rubi04_01_01_01Rule012SinPowerClosedForm.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (InverseFunctionDerivativeLaws.complex.root)
    (B := undefinedOnBranchCutsOf R.body R.offCutComplex) ?_
    (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _))
  intro env t ht
  have h (v : ℂ) := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
      (env := Function.update env "x" v)).1
  refine ⟨ht.mono fun v hv => (h v hv).1, ht.mono fun v hv => ?_⟩
  have hx := ((h v hv).2 (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (by simp [R, rubi04_01_01_01Rule012SinPowerClosedFormAwayFromBranchCuts])).2
  simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hx
  refine ⟨?_, ⟨intValue?_two_complex, .inl hx⟩, ?_⟩
  · change Complex.cos (env "c" + env "d" * v) ≠ 0
    intro hzero
    exact Complex.slitPlane_ne_zero hx (by rw [hzero]; ring)
  · change (1 - Complex.sin (env "c" + env "d" * v)^2) ∈ Complex.slitPlane
    have hsq := Complex.sin_sq_add_cos_sq (env "c" + env "d" * v)
    rw [show 1 - Complex.sin (env "c" + env "d" * v)^2 = Complex.cos (env "c" + env "d" * v)^2 by linear_combination -hsq]
    exact hx


theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (R : EllipticRadicandLaws I P) (two : I.lt 0 2)
    (hroot : ∀ u p, P.powDefined u p → (∀ k : ℤ, p ≠ k) → I.rootDefined u 2)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (sin : ∀ u, HasDerivAt I.sin (I.cos u) u) (cos : ∀ u, HasDerivAt I.cos (-I.sin u) u)
    (sc : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.conditions rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.body rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hab, hn, ha, hb, hd, hn0⟩ := hcs
  have ha0 := (H.inv_pos a ha).2
  have h20 := (H.inv_pos 2 two).2
  have hn' : ∀ k : ℤ, n ≠ k := fun k hk => hn (2 * k) (by rw [hk]; push_cast; ring)
  have hq : ∀ k : ℤ, n + -2⁻¹ ≠ k := fun k hk => hn (2 * k + 1) (by
    push_cast; field_simp at hk; linear_combination hk)
  -- the powers of `w = a + b sin u`
  have pw : ∀ w, P.powDefined w n → w ≠ 0 ∧ I.rootDefined w 2 ∧ P.powDefined (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) ∧
      P.powDefined a (n + -2⁻¹) ∧ P.powDefined 2 (n + -2⁻¹) ∧
      P.pow w n = P.pow 2 (n + -2⁻¹) * P.pow a (n + -2⁻¹) * P.pow (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) *
        I.root w 2 := fun w hw => by
    have w0 := K.ne_zero _ _ hw
    have wr := hroot w n hw hn'
    have d1 := R.defined w (n + -2⁻¹) wr w0
    obtain ⟨d2, d3, e1⟩ := H.split A ha d1
    obtain ⟨d4, d5, e2⟩ := H.split A two d2
    refine ⟨w0, wr, d4, d3, d5, ?_⟩
    have e3 : I.root w 2 = P.pow w 2⁻¹ := by
      have := (A.mul_int w 4⁻¹ 2 (R.defined _ _ wr w0)).2
      have h4 : (4 : 𝕜)⁻¹ * ((2 : ℤ) : 𝕜) = 2⁻¹ := by norm_num
      rw [h4] at this
      rw [R.root_sq w wr w0, this]
      norm_cast
    have e4 := (A.add w (n + -2⁻¹) 2⁻¹ d1 (R.defined _ _ wr w0)).2
    rw [neg_add_cancel_right] at e4
    rw [e4, e1, e2, e3]
    ring
  have e2 : ∀ s, 1 - 2⁻¹ * (1 + -(b * s * a⁻¹)) = 2⁻¹ * (a⁻¹ * (a + b * s)) := fun s => by
    field_simp; ring
  have hsv : ∀ v, HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * v) * d) v := fun v =>
    (sin _).comp v (by simpa using ((hasDerivAt_id' v).const_mul d).const_add c)
  have key : ∀ v, P.powDefined (a + b * I.sin (c + d * v)) n → _ := fun v hv =>
    H.comp_symm (a := 2⁻¹ + -n) (b := 2⁻¹) (c := 3 * 2⁻¹) (p := n + -2⁻¹) (t := v)
      (z := fun v => 2⁻¹ * (1 + -(b * I.sin (c + d * v) * a⁻¹)))
      (z' := 2⁻¹ * -(b * (I.cos (c + d * v) * d) * a⁻¹))
      (Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by field_simp)) (by field_simp; norm_num) (by ring) hq
      (by rw [e2]; exact (pw _ hv).2.2.1)
      ((((hsv v).const_mul b).mul_const a⁻¹).fun_neg.const_add 1 |>.const_mul 2⁻¹)
  have p0 := hF.self_of_nhds
  obtain ⟨w0, wr, d1, d2, d3, e3⟩ := pw _ p0
  obtain ⟨h1, F', h2, h3⟩ := key t p0
  rw [e2] at h3
  have r0 := R.root_ne_zero wr w0
  have r2 := R.sq _ wr
  have hr := (rd _ wr w0).comp t (((hsv t).const_mul b).const_add a)
  have hc : HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    (cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  have hsc := sc (c + d * t)
  have e4 : n + 2⁻¹ = (n + -2⁻¹) + 1 := by field_simp; ring
  refine ⟨⟨⟨⟨e4 ▸ K.defined_add_one d3, d2⟩, hF.mono fun v hv => (pw _ hv).2.1,
    hF.mono fun v hv => Or.inl ⟨hd, R.root_ne_zero (pw _ hv).2.1 (pw _ hv).1⟩⟩, Or.inl ha0,
    hF.mono fun v hv => (key v hv).1⟩,
    ((((hc.const_mul (P.pow 2 (n + 2⁻¹) * P.pow a (n + -2⁻¹) * b)).fun_mul
      ((hr.fun_inv r0).mul_const d⁻¹)).fun_mul h2).fun_neg).congr_deriv ?_⟩
  rw [e3, e4, K.pow_add_one _ h20]
  simp only [Function.comp] at *
  generalize F 2⁻¹ (2⁻¹ + -n) (3 * 2⁻¹) (2⁻¹ * (1 + -(b * I.sin (c + d * t) * a⁻¹))) = W at *
  generalize P.pow (2⁻¹ * (a⁻¹ * (a + b * I.sin (c + d * t)))) (n + -2⁻¹) = X at *
  generalize I.root (a + b * I.sin (c + d * t)) 2 = r at *
  generalize P.pow 2 (n + -2⁻¹) = p at *
  generalize P.pow a (n + -2⁻¹) = q at *
  generalize I.sin (c + d * t) = s, I.cos (c + d * t) = u at *
  -- `X` from the equation, and `cos²` in terms of `z` and `r²`
  have hX : X = (1 + -(b * s * a⁻¹)) * F' + W := by
    have : (2 : 𝕜) * 2⁻¹ = 1 := by field_simp
    linear_combination (-2 : 𝕜) * h3 + (X - W - (1 + -(b * s * a⁻¹)) * F') * this
  have hu : a ^ 2 * u ^ 2 = (a - b * s) * r ^ 2 := by
    rw [r2]; linear_combination a ^ 2 * hsc - s ^ 2 * hab
  have hu' : u ^ 2 = (a - b * s) * r ^ 2 * (a ^ 2)⁻¹ := by field_simp; linear_combination hu
  have hb2 : b ^ 2 = a ^ 2 := by linear_combination -hab
  rw [hX]
  field_simp
  linear_combination p * q * (W * a + r ^ 2 * F') * (hu + u ^ 2 * hb2) - p * q * W * a * r ^ 2 * r2

theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.heads rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.heads]) hE) (EllipticRadicandLaws.real E) two_pos
    (fun u p hu hp => ⟨FieldInterpretation.real.toInt?_eq _ _ |>.2 (by norm_num), (hu.resolve_right fun h => h.2.elim hp).le⟩)
    (InverseFunctionDerivativeLaws.real.root) Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq⟩

theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.heads rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.heads]) hE) (EllipticRadicandLaws.complex E) ⟨rfl, rfl, by simp⟩
    (fun u p hu hp => ⟨FieldInterpretation.complex.toInt?_eq _ _ |>.2 (by norm_num), Or.inl (hu.resolve_right fun h => h.2.elim hp)⟩)
    (InverseFunctionDerivativeLaws.complex.root) Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq⟩

end

end OSR.Rubi
