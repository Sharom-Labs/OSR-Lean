module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRule030
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (a sec u)^m (b tan u)^n du` over ℝ: `z = sin² u` and `1 - z = cos² u`, which is not `0` where the
integrand is defined.  Over ℂ `cos² u` can be on the cut of its power in the result. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {B : Expr}
    (hRestrict : ∀ (env : String → 𝕜) (t : 𝕜),
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) B) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.body) ∧
      (∀ᶠ v in 𝓝 t, (∀ q, P.powDefined (I.cos (env "e" + env "f" * v) ^ 2) q) ∧
        Off (I.sin (env "e" + env "f" * v) ^ 2)))
    (hValue : ∀ env, evalWithPowers I P env B = evalWithPowers I P env rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.body) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.conditions B rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.result := by
  intro env hcs t hBody
  obtain ⟨hF, hGuard⟩ := hRestrict env t hBody
  simp [rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, hValue] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hn, -, ha, hf, -, hb, -⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬IsNonpositiveInteger ((n + 1) * 2⁻¹) := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast fun k hk => hn (k - 1) (by
    push_cast; rw [← hk]; field_simp; ring)
  have hn1 : n + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  have p1 := hF2.self_of_nhds
  have p2 := hF4.self_of_nhds
  have ne2 : ∀ v, I.tanDefined (e + f * v) → I.cos (e + f * v) ≠ 0 := fun v hv => C.tan_ne _ hv
  have c0 := ne2 t hF3.self_of_nhds
  have hAt := hGuard.self_of_nhds
  have s0 : I.sin (e + f * t) ≠ 0 := by
    have := right_ne_zero_of_mul (K.ne_zero _ _ p2)
    rw [C.tan_eq] at this
    exact left_ne_zero_of_mul this
  refine ⟨⟨⟨⟨⟨⟨hF1, hF2⟩, hF3, hF4.mono fun v hv => K.defined_add_one hv⟩,
    hGuard.mono fun _ hv => hv.1 _⟩, .inl ⟨⟨hb, hf⟩, hn1⟩⟩,
    hGuard.mono fun _ hv => .inr ⟨by ring, hB, .inl hv.2⟩⟩, ?_⟩
  simp only [C.tan_eq, C.sec_eq] at p1 p2 ⊢
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have d1 := K.hasDerivAt_comp_div (f := fun v => a * (I.cos (e + f * v))⁻¹) (p := m) p1
    ((dc.fun_inv c0).const_mul a)
  have d2 := K.hasDerivAt_comp_div (f := fun v => b * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹))
    (p := n + 1) (K.defined_add_one p2) ((ds.fun_mul (dc.fun_inv c0)).const_mul b)
  have d3 := K.hasDerivAt_comp_div (f := fun v => I.cos (e + f * v) ^ 2) (p := (m + n + 1) * 2⁻¹)
    (hAt.1 _) (dc.fun_pow 2)
  have hsc := C.sq (e + f * t)
  have h := (H.hasDerivAt_factor_mul_symm (a := (m + n + 1) * 2⁻¹) (b := (n + 1) * 2⁻¹) (c := (n + 3) * 2⁻¹)
    (p := -((m + n + 1) * 2⁻¹)) (ρ := 2 * f * I.cos (e + f * t) * (I.sin (e + f * t))⁻¹)
    (y := fun v => P.pow (a * (I.cos (e + f * v))⁻¹) m *
      P.pow (b * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹)) (n + 1) *
      P.pow (I.cos (e + f * v) ^ 2) ((m + n + 1) * 2⁻¹)) (z := fun v => I.sin (e + f * v) ^ 2) hB
    (by ring) rfl hAt.2 (((d1.fun_mul d2).fun_mul d3).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).mul_const
        ((n + 1)⁻¹ * (f⁻¹ * b⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by linear_combination -hsc
  have e2 : P.pow (I.cos (e + f * t) ^ 2) ((m + n + 1) * 2⁻¹) *
      P.pow (I.cos (e + f * t) ^ 2) (-((m + n + 1) * 2⁻¹)) = 1 := by
    rw [← (A.add _ _ _ (hAt.1 _) (hAt.1 _)).2, add_neg_cancel]
    simpa using K.pow_int (I.cos (e + f * t) ^ 2) 0
  rw [e1, K.pow_add_one n (K.ne_zero _ _ p2)]
  generalize P.pow (I.cos (e + f * t) ^ 2) ((m + n + 1) * 2⁻¹) = X at *
  generalize P.pow (I.cos (e + f * t) ^ 2) (-((m + n + 1) * 2⁻¹)) = Y at *
  generalize P.pow (a * (I.cos (e + f * t))⁻¹) m = Z at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W at *
  field_simp
  linear_combination Z * W * e2

theorem rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.heads rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E)
    (fun env _ hF => ⟨hF, hF.mono fun v hv => by
      simp [rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm, DefinedWithPowers, evalWithPowers] at hv
      have h : Real.cos (env "e" + env "f" * v) ≠ 0 := hv.2.1
      have h1 := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have h2 := sq_pos_of_ne_zero h
      exact ⟨fun _ => .inl h2, by change Real.sin (env "e" + env "f" * v)^2 < 1; linarith⟩⟩)
    (fun _ => rfl)⟩

/-- Keep the closed form where the square in its denominator is off the nonpositive real ray. -/
def rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm with
    id := "integration.rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts"
    offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
    description := "Hypergeometric closed form off the denominator power and hypergeometric cuts" }

noncomputable def rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.heads

private theorem rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.conditions rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.body rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.offCutComplex := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts, List.mem_singleton] at he
  subst e
  have hcs := hc _ (List.mem_of_getElem? (i := 3) rfl)
  have hf : env "f" ≠ 0 := by simpa [rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hcs
  refine ⟨.of_forall fun _ => by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff], ?_⟩
  have ev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) = Complex.cos (env "e" + env "f" * v)^2 := by
    simp [evalWithPowers, K.pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  simp only [ev]
  exact hasNonzeroDerivativeNear_cosine_square (E := E) hf

/-- Instance: `a=b=f=1, e=π/4, x=0, m=n=1/2`. -/
theorem rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.heads rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_of_laws K
    (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.heads) (by simp [R, rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts.heads, rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (B := undefinedOnBranchCutsOf R.body R.offCutComplex) ?_
    (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _)
  intro env t ht
  have h (v : ℂ) := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
      (env := Function.update env "x" v)).1
  refine ⟨ht.mono fun v hv => (h v hv).1, ht.mono fun v hv => ?_⟩
  have hx := ((h v hv).2 (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (by simp [R, rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAwayFromBranchCuts])).2
  simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hx
  refine ⟨fun _ => .inl hx, ?_⟩
  change (1 - Complex.sin (env "e" + env "f" * v)^2) ∈ Complex.slitPlane
  have hsq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * v)
  rw [show 1 - Complex.sin (env "e" + env "f" * v)^2 = Complex.cos (env "e" + env "f" * v)^2 by linear_combination -hsq]
  exact hx

end

end OSR.Rubi
