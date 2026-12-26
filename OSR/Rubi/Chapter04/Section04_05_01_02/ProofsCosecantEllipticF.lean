module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRule047
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem hasDerivAt_elliptic_f_with_root_factors (E : HeadInterpretation ℂ)
    {P w W : ℂ → ℂ} {m C W' t : ℂ} (hP : DifferentiableAt ℂ P t) (hP0 : P t ≠ 0)
    (hw : DifferentiableAt ℂ w t) (hw0 : w t ≠ 0)
    (hW : ∀ v, w v ^ 2 = W v) (hW' : HasDerivAt W W' t)
    (h : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m * W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m * W v)) = C) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticFDomain (ComplexFunctions.arcsin (w v)) m) ∧
      HasDerivAt (fun v => P v * (ComplexFunctions.sqrt (1 - W v) * ComplexFunctions.sqrt (1 - m * W v)) *
        complexEllipticF (ComplexFunctions.arcsin (w v)) m) (P t * (W' / (2 * w t))) t := by
  have rs₁ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.1⟩, Complex.slitPlane_ne_zero hv.1⟩)
  have rs₂ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - m * w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.2.1⟩, Complex.slitPlane_ne_zero hv.2.1⟩)
  obtain ⟨_, hD, hd⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticF_of_arcsin rs₁ rs₂ hw.hasDerivAt
  have d₁ := complex_sqrt_differentiable (u := fun v => 1 - W v) h.self_of_nhds.1
    (hW'.differentiableAt.const_sub 1)
  have d₂ := complex_sqrt_differentiable (u := fun v => 1 - m * W v) h.self_of_nhds.2.1
    ((hW'.differentiableAt.const_mul m).const_sub 1)
  have r₁ := complex_sqrt_ne_zero h.self_of_nhds.1
  have r₂ := complex_sqrt_ne_zero h.self_of_nhds.2.1
  refine ⟨hD, (hasDerivAt_mul_of_sq_eventually_const (hP.fun_mul (d₁.fun_mul d₂))
    (h.mono fun v hv => by simpa [mul_pow, ComplexFunctions.sqrt] using hv.2.2)
    (mul_ne_zero hP0 (mul_ne_zero r₁ r₂)) hd).congr_deriv ?_⟩
  have he : 2 * w t * deriv w t = W' := by
    have hdW := (hw.hasDerivAt.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (hW v).symm)
    simpa using hdW.unique hW'
  change P t * (ComplexFunctions.sqrt (1 - W t) * ComplexFunctions.sqrt (1 - m * W t)) *
    ((ComplexFunctions.sqrt (1 - m * w t ^ 2))⁻¹ * ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * deriv w t)) = _
  rw [hW, ← he]
  field_simp [r₁, r₂]
  rw [mul_comm (W t) m, mul_div_cancel_left₀ _ r₂]

def cscEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def cscEllipticCut (positive : Bool) : Expr :=
  let b := if positive then Expr.var "b" else Expr.app1 .neg (.var "b")
  let k := Expr.app1 .csc cscEllipticArgument
  let q := if positive then Expr.app2 .sub (.int 1) k else Expr.app2 .add (.int 1) k
  .app2 .div (.app2 .mul b q) (.app2 .add (.var "a") b)

/-- A square root of the nonzero constant, using the principal logarithm. Its
value is the principal root even when the constant is on the negative real axis. -/
def cscEllipticConstantRoot : Expr :=
  .app1 .exp (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.var "b"))) (.pow (.int 2) (.int (-1))))

/-- The printed elliptic F primitive, with the two varying square-root cuts. -/
def rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts"
    result :=
      let k := Expr.app1 .csc cscEllipticArgument
      let w := Expr.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") k)) (.int 2))
        (.pow cscEllipticConstantRoot (.int (-1)))
      let m := Expr.app2 .div (.app2 .add (.var "a") (.var "b")) (.app2 .sub (.var "a") (.var "b"))
      let p := Expr.app2 .mul (.int (-2)) (.app2 .div cscEllipticConstantRoot
        (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .cot cscEllipticArgument)))
      let q := Expr.app2 .mul (.app2 .root (cscEllipticCut true) (.int 2)) (.app2 .root (cscEllipticCut false) (.int 2))
      .app2 .mul (.app2 .mul p q) (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin w, m]))
    offCutComplex := [cscEllipticCut true, cscEllipticCut false] }

noncomputable def rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm.heads

private theorem csc_elliptic_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.conditions rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.body rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts, rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "e" = e', hd : env "f" = f at *
  obtain ⟨h1, f0, a0, b0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  simp only [rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [cscEllipticCut, cscEllipticArgument, DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv, ha, hb, hc, hd, hab, hab', a0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(b * (a + b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab)))).const_add (b * (a + b)⁻¹)).congr fun v => ?_
    simp [cscEllipticCut, cscEllipticArgument, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * (a + -b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab')))).const_add (-(b * (a + -b)⁻¹))).congr fun v => ?_
    simp [cscEllipticCut, cscEllipticArgument, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring

/-- The printed elliptic F primitive off its branch cuts. For example,
`a = 3, b = -1, e = π/6, f = 1, x = 0` gives radicands `1/2` and `3/4`. -/
theorem rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads .complex := by
  let R := rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts])
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => csc_elliptic_branch_cuts_thin_complex E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = complexEllipticF φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ ComplexEllipticFDomain φ m := H.dom
  simp [R, rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts,
    rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm, cscEllipticCut, cscEllipticArgument, cscEllipticConstantRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, sub_eq_add_neg, neg_mul] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hΔ, hf, _, hb⟩ := hc
  have hp : a + b ≠ 0 := fun h => hΔ (by linear_combination (a - b) * h)
  have hlog : Complex.exp (Complex.log (a+b) * 2⁻¹) = ComplexFunctions.sqrt (a+b) :=
    (Complex.cpow_def_of_ne_zero hp _).symm
  rw [hlog] at ⊢
  have hm : a + -b ≠ 0 := fun h => hΔ (by linear_combination (a + b) * h)
  let u := fun v => e + f * v
  let k := fun v => ComplexFunctions.csc (u v)
  let A := fun v => a + b * k v
  let r := ComplexFunctions.sqrt (a+b)
  let m := (a+b)*(a + -b)⁻¹
  let W := fun v => A v*(a+b)⁻¹
  let w := fun v => ComplexFunctions.sqrt (A v)*r⁻¹
  let P := fun v => -2*r*(b*f*Complex.cot (u v))⁻¹
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hr : r ≠ 0 := fun h => hp (by simpa [r,h] using (sq (a+b)).symm)
  have hw : ∀ v, w v ^ 2 = W v := fun v => by simp [w,W,r,mul_pow,inv_pow,sq]
  have h₁ (v : ℂ) : b*(1 + -k v)*(a+b)⁻¹ = 1 - W v := by dsimp [W,A]; field_simp; ring
  have h₂ (v : ℂ) : -(b*(1 + k v)*(a + -b)⁻¹) = 1 - m*W v := by dsimp [m,W,A]; field_simp; ring
  have cuts : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2] with v hv hv'
    exact ⟨h₁ v ▸ hv, h₂ v ▸ (by simpa only [div_eq_mul_inv, neg_mul] using hv')⟩
  have hsin := hF.1
  have hcos : ∀ᶠ v in 𝓝 t, Complex.cos (u v) ≠ 0 := by
    filter_upwards [cuts] with v hv hc
    have hk := csc_sq_eq_one_of_cos_eq_zero hc
    apply mul_ne_zero (Complex.slitPlane_ne_zero hv.1) (Complex.slitPlane_ne_zero hv.2)
    rw [← h₁, ← h₂]
    linear_combination (b^2*(a+b)⁻¹*(a + -b)⁻¹) * hk
  have hA : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.2,hF.2.2] with v hv hn
    exact mem_slitPlane_of_sqrt_ne_zero hv (K.ne_zero_of_ne_zero_or_powDefined_neg_one hn)
  have dA := ((cosecant_deriv hsin.self_of_nhds).const_mul b).const_add a
  have dw : DifferentiableAt ℂ w t :=
    (complex_sqrt_differentiable hA.self_of_nhds dA.differentiableAt).mul_const _
  have dcot : DifferentiableAt ℂ (fun v => Complex.cot (u v)) t := by
    simpa only [Complex.cot_eq_cos_div_sin, Function.comp_def, Pi.div_apply] using
      (((Complex.differentiableAt_cos.comp t (f := u) (by fun_prop)).fun_div
        (Complex.differentiableAt_sin.comp t (f := u) (by fun_prop)) hsin.self_of_nhds))
  have hc0 := complex_cot_ne hcos.self_of_nhds hsin.self_of_nhds
  have dP : DifferentiableAt ℂ P t :=
    ((dcot.const_mul (b*f)).inv (mul_ne_zero (mul_ne_zero hb hf) hc0)).const_mul _
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v)) = (4:ℂ)*(f^2*(a + -b))⁻¹ := by
    filter_upwards [cuts,hsin,hcos] with v hv hs hc
    refine ⟨hv.1,hv.2,?_⟩
    rw [← h₁, ← h₂]
    have he := neg_cot_sq_eq_one_sub_csc_sq hs
    have hc0 := complex_cot_ne hc hs
    simp only [P,mul_pow,inv_pow,r,sq]
    field_simp
    change -Complex.cot (u v)^2 = 1 - k v^2 at he
    linear_combination 4 * he
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_f_with_root_factors E dP
      (mul_ne_zero (mul_ne_zero (by norm_num) hr) (inv_ne_zero (mul_ne_zero (mul_ne_zero hb hf) hc0)))
      dw (mul_ne_zero (complex_sqrt_ne_zero hA.self_of_nhds) (inv_ne_zero hr)) hw (dA.mul_const _) hconst
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hdom | exact hsin | exact hb | exact hf | exact hA.mono (fun v hv => .inl hv) |
      exact hC.1.mono (fun v hv => .inl hv) | exact hC.2.mono (fun v hv => .inl (by simpa only [div_eq_mul_inv, neg_mul] using hv)) |
      (solve | simp [hp, hm, hr, r]) | exact (hsin.and hcos).mono (fun _ hv => complex_cot_ne hv.2 hv.1) |
      (exact cuts.mono fun v hv => by change 1 - w v ^ 2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have hs0 := hsin.self_of_nhds
      have rq := sq (a+b)
      change P t * ((b * -(f * Complex.cos (u t) * (Complex.sin (u t) ^ 2)⁻¹) * (a+b)⁻¹) / (2 * w t)) = _
      dsimp only [P,w,r]
      rw [Complex.cot_eq_cos_div_sin]
      change _ = ComplexFunctions.csc (u t) * (ComplexFunctions.sqrt (A t))⁻¹
      rw [ComplexFunctions.csc]
      field_simp [complex_sqrt_ne_zero hA.self_of_nhds, hcos.self_of_nhds]
      rw [rq]
    · dsimp only
      rw [← h₁, ← h₂]
      dsimp only [P,u,k,w,A,m,r]
      rw [Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin]

      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

end OSR.Rubi
