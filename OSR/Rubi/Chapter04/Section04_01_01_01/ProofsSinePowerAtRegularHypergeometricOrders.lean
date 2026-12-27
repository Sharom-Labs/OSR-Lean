module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules012To021
public import OSR.Toolkit.EllipticRoot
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

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- Keep the written coefficient divisors and exclude just the poles of the lower Gauss parameter. -/
def rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders : CalculusRule :=
  { rubi04_01_01_01Rule012SinPowerClosedForm with
    id := "integration.rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:10"
    conditions := [.or (.nint (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.gt (.var "n") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.heads : List HeadSemantics := [Heads.hypergeometric2F1]

theorem rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders_excluded_points_isolated [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (C : TrigAndExpLaws I) (R : EllipticRadicandLaws I P)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (pos : ∀ n : 𝕜, I.lt (-1) n → ¬IsNonpositiveInteger ((n + 1) * 2⁻¹))
    {B : Expr}
    (hRestrict : ∀ (env : String → 𝕜) (t : 𝕜),
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) B) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.body) ∧
      (∀ᶠ v in 𝓝 t, let u := env "c" + env "d" * v;
        I.cos u ≠ 0 ∧ I.rootDefined (I.cos u ^ 2) 2 ∧ Off (I.sin u ^ 2)))
    (hValue : ∀ env, evalWithPowers I P env B = evalWithPowers I P env rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.body) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.conditions rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.body rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.excluded ∧
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.conditions B
      rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.result := by
  have cd : ∀ c d t : 𝕜, HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    fun c d t => (C.cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  refine ⟨fun env hcs t _ e he => ?_, ?_⟩
  · simp [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders, rubi04_01_01_01Rule012SinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and, Function.update_self,
      Function.update_of_ne (show "c" ≠ "x" by decide),
      Function.update_of_ne (show "d" ≠ "x" by decide)]
    have h := cd (env "c") (env "d") t
    by_cases h0 : I.cos (env "c" + env "d" * t) = 0
    · refine h.eventually_ne (mul_ne_zero (neg_ne_zero.2 fun hs => ?_) hcs.2.2)
      have := C.sq (env "c" + env "d" * t)
      rw [h0, hs] at this
      simp at this
    · exact nhdsWithin_le_nhds (h.continuousAt.eventually_ne h0)
  intro env hcs t hBody
  obtain ⟨hF1, hGuard⟩ := hRestrict env t hBody
  simp [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders, rubi04_01_01_01Rule012SinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, hValue] at hcs hF1 ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hn, hb, hd⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬IsNonpositiveInteger ((n + 1) * 2⁻¹) := hn.elim
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (pos n)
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

theorem rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.heads rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders_excluded_points_isolated (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.heads]) hE) (TrigAndExpLaws.realWithHeads E) (EllipticRadicandLaws.real E) (InverseFunctionDerivativeLaws.real.root)
    (fun n hn => not_isNonpositiveInteger_iff.2 fun k hk => by
      have hp : -1 < n := hn
      linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
    (B := undefinedAtZerosOf rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.body rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.excluded)
    (fun env _ hF => by
      have hBody := hF.mono fun v hv => (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hv |>.1
      simp [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders, rubi04_01_01_01Rule012SinPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers] at hF
      exact ⟨hBody, hF.2.mono fun v hv => by
        let u := env "c" + env "d" * v
        have hc : Real.cos u ≠ 0 := hv
        have hsq := sq_pos_of_ne_zero hc
        refine ⟨hc, ⟨intValue?_two_real, hsq.le⟩, ?_⟩
        change Real.sin u ^ 2 < 1
        linarith [Real.sin_sq_add_cos_sq u]⟩)
    (fun env => evalWithPowers_excludedExpressionsNonzero _ _ env _ _)⟩

/-- Keep the closed form where the square in its denominator is off the nonpositive real ray, including zero. -/
def rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders with
    id := "integration.rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts"
    excluded := []
    offCutComplex := [(.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))]
    description := "Hypergeometric closed form off the square-root and hypergeometric cuts" }

noncomputable def rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.heads

private theorem rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.conditions rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.body rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.offCutComplex := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts, List.mem_singleton] at he
  subst e
  have hcs := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hf : env "d" ≠ 0 := by simpa [rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hcs
  refine ⟨.of_forall fun _ => by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff], ?_⟩
  have ev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) = Complex.cos (env "c" + env "d" * v)^2 := by
    simp [evalWithPowers, K.pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  simp only [ev]
  exact hasNonzeroDerivativeNear_cosine_square (E := E) hf

theorem rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.heads rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine And.right (rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders_excluded_points_isolated K
    (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.heads) (by simp [R, rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts.heads, rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (InverseFunctionDerivativeLaws.complex.root)
    (fun n hn => by
      have hp := ((complex_lt_iff (-1) n).1 hn).2.2
      rw [not_isNonpositiveInteger_iff]
      intro k hk
      have h := congrArg Complex.re hk
      norm_num [Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.inv_im] at h hp
      linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
    (B := undefinedOnBranchCutsOf R.body R.offCutComplex) ?_
    (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _))
  intro env t ht
  have h (v : ℂ) := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
      (env := Function.update env "x" v)).1
  refine ⟨ht.mono fun v hv => (h v hv).1, ht.mono fun v hv => ?_⟩
  have hx := ((h v hv).2 (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (by simp [R, rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrdersAwayFromBranchCuts])).2
  simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, Function.update_of_ne, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hx
  refine ⟨?_, ⟨intValue?_two_complex, .inl hx⟩, ?_⟩
  · change Complex.cos (env "c" + env "d" * v) ≠ 0
    intro hzero
    exact Complex.slitPlane_ne_zero hx (by rw [hzero]; ring)
  · change (1 - Complex.sin (env "c" + env "d" * v)^2) ∈ Complex.slitPlane
    have hsq := Complex.sin_sq_add_cos_sq (env "c" + env "d" * v)
    rw [show 1 - Complex.sin (env "c" + env "d" * v)^2 = Complex.cos (env "c" + env "d" * v)^2 by linear_combination -hsq]
    exact hx

end OSR.Rubi
