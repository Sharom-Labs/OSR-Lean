module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRule009
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRootFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def weightedCscEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def weightedCscEllipticCut (positive : Bool) : Expr :=
  let b := if positive then Expr.var "b" else Expr.app1 .neg (.var "b")
  let k := Expr.app1 .csc weightedCscEllipticArgument
  let q := if positive then Expr.app2 .sub (.int 1) k else Expr.app2 .add (.int 1) k
  .app2 .div (.app2 .mul b q) (.app2 .add (.var "a") b)

/-- The printed elliptic F primitive, with the two varying square-root cuts. -/
def rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .exp (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.pow (.var "A") (.int (-1)))))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app1 .exp (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.pow (.var "A") (.int (-1)))))) (.pow (.int 2) (.int (-1))))) (.int (-1))))), (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int (-1))))])))
    offCutComplex := [weightedCscEllipticCut true, weightedCscEllipticCut false] }

noncomputable def rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm.heads

private theorem weighted_csc_elliptic_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.conditions rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.body rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts, rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "e" = e', hd : env "f" = f at *
  obtain ⟨h1, _, f0, _, _, a0, b0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  simp only [rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [weightedCscEllipticCut, weightedCscEllipticArgument, DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv, ha, hb, hc, hd, hab, hab', a0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(b * (a + b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab)))).const_add (b * (a + b)⁻¹)).congr fun v => ?_
    simp [weightedCscEllipticCut, weightedCscEllipticArgument, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * (a + -b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab')))).const_add (-(b * (a + -b)⁻¹))).congr fun v => ?_
    simp [weightedCscEllipticCut, weightedCscEllipticArgument, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring

/-- The printed elliptic F primitive off its branch cuts. For example,
`a = 3, b = -1, e = π/6, f = A = B = 1, x = 0` gives radicands `1/2` and `3/4`. -/
theorem rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_csc_elliptic_branch_cuts_thin_complex E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R, rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts,
    rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm, weightedCscEllipticCut, weightedCscEllipticArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, sub_eq_add_neg, neg_mul] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "A" = M, env "B" = N, env "e" = e, env "f" = f at *
  obtain ⟨hΔ, hMN, hf, hM, hN, _, hb⟩ := hc
  have hp : a + b ≠ 0 := fun h => hΔ (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hΔ (by linear_combination (a+b)*h)
  let ε := N*M⁻¹
  have hε2 : ε^2 = 1 := by dsimp [ε]; field_simp; linear_combination -hMN
  have heps : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε2
  let U := a+b*ε
  let V := a-b*ε
  have hU : U ≠ 0 := by
    rcases heps with h|h
    · simpa [U,h] using hp
    · simpa [U,h] using hm
  have hV : V ≠ 0 := by
    rcases heps with h|h
    · simpa [V,h,sub_eq_add_neg] using hm
    · simpa [V,h,sub_eq_add_neg] using hp
  have hlog : Complex.exp (Complex.log U * 2⁻¹) = ComplexFunctions.sqrt U :=
    (Complex.cpow_def_of_ne_zero hU _).symm
  have hU' : a+b*N*M⁻¹ = U := by dsimp only [U,ε]; ring
  rw [hU',hlog] at ⊢
  let u := fun v => e + f * v
  let k := fun v => ComplexFunctions.csc (u v)
  let A := fun v => a + b * k v
  let r := ComplexFunctions.sqrt U
  let m := U*V⁻¹
  let W := fun v => A v*U⁻¹
  let w := fun v => ComplexFunctions.sqrt (A v)*r⁻¹
  let D := M*b-a*N
  have hD : D = -N*V := by
    dsimp only [D,V,ε]
    have h : N^2 = M^2 := by linear_combination -hMN
    field_simp [hM]; linear_combination -b*h
  have hD0 : D ≠ 0 := hD ▸ mul_ne_zero (neg_ne_zero.2 hN) hV
  let P := fun v => -2*D*r*(b^2*f*Complex.cot (u v))⁻¹
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hr : r ≠ 0 := fun h => hU (by simpa [r,h] using (sq U).symm)
  have hw : ∀ v, w v ^ 2 = W v := fun v => by simp [w,W,r,mul_pow,inv_pow,sq]
  have h₁ (v : ℂ) : b*(ε-k v)*U⁻¹ = 1 - W v := by dsimp only [W,A]; field_simp [hU]; dsimp only [U]; ring
  have h₂ (v : ℂ) : -b*(ε+k v)*V⁻¹ = 1 - m*W v := by dsimp only [m,W,A]; field_simp [hU,hV]; dsimp only [U,V]; ring
  have cuts : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2] with v hv hv'
    rw [← h₁, ← h₂]
    rcases heps with h|h
    · exact ⟨by simpa [h,U,k,u,sub_eq_add_neg] using hv, by simpa [h,V,k,u,sub_eq_add_neg,neg_mul] using hv'⟩
    · constructor
      · convert hv' using 1
        simp [h,U,k,u]; ring
      · convert hv using 1
        simp [h,V,k,u]; ring
  have hsin := hF.1
  have hcos : ∀ᶠ v in 𝓝 t, Complex.cos (u v) ≠ 0 := by
    filter_upwards [cuts] with v hv hc
    have hk := csc_sq_eq_one_of_cos_eq_zero hc
    apply mul_ne_zero (Complex.slitPlane_ne_zero hv.1) (Complex.slitPlane_ne_zero hv.2)
    rw [← h₁, ← h₂]
    linear_combination b^2*U⁻¹*V⁻¹ * (hk - hε2)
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
    ((dcot.const_mul (b^2*f)).inv (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hf) hc0)).const_mul _
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v)) = 4*D^2*r^2*(b^2*f^2*U*V)⁻¹ := by
    filter_upwards [cuts,hsin,hcos] with v hv hs hc
    refine ⟨hv.1,hv.2,?_⟩
    rw [← h₁, ← h₂]
    have he := neg_cot_sq_eq_one_sub_csc_sq hs
    have hc0 := complex_cot_ne hc hs
    change -Complex.cot (u v)^2 = 1 - k v^2 at he
    have hprod : (ε-k v)*(ε+k v) = -Complex.cot (u v)^2 := by
      linear_combination hε2 - he
    calc
      _ = P v ^ 2 * (-b^2*U⁻¹*V⁻¹*((ε-k v)*(ε+k v))) := by ring
      _ = _ := by
        rw [hprod]
        simp only [P,mul_pow,inv_pow]
        field_simp [hb,hf,hU,hV,hc0]; norm_num
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_e_with_root_factors E dP
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hD0) hr)
        (inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hf) hc0)))
      dw (mul_ne_zero (complex_sqrt_ne_zero hA.self_of_nhds) (inv_ne_zero hr)) hw (dA.mul_const _) hconst
  have hm' : (a*M+b*N)*((a*M+-(b*N))⁻¹) = m := by
    dsimp only [m,U,V,ε]
    have h1 : a*M+-(b*N) = (a-b*(N*M⁻¹))*M := by field_simp; ring
    have h2 : a*M+b*N = (a+b*(N*M⁻¹))*M := by field_simp
    rw [h1,h2,mul_inv]; field_simp [hM,hV]
  have hVM : a*M+-(b*N) ≠ 0 := by
    rw [show a*M+-(b*N) = V*M by dsimp [V,ε]; field_simp; ring]
    exact mul_ne_zero hV hM
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact (by simpa only [hm'] using hdom) | exact hsin |
      exact .inl hM | exact .inl hVM | exact hU |
      exact hA.mono (fun v hv => .inl hv) | exact hC.1.mono (fun v hv => .inl hv) |
      exact hC.2.mono (fun v hv => .inl hv) |
      (solve | simp [hp, hm, hr, r]) | exact (hsin.and hcos).mono (fun _ hv => .inl ⟨⟨hb,hf⟩,complex_cot_ne hv.2 hv.1⟩) |
      (exact cuts.mono fun v hv => by change 1 - w v ^ 2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have hs0 := hsin.self_of_nhds
      have rq : r^2 = U := sq _
      change P t * ((b * -(f * Complex.cos (u t) * (Complex.sin (u t) ^ 2)⁻¹) * U⁻¹) / (2 * w t)) * (1-m*W t) = _
      rw [← h₂]
      dsimp only [P,w]
      rw [Complex.cot_eq_cos_div_sin]
      change _ = k t * (M+N*k t) * (ComplexFunctions.sqrt (A t))⁻¹
      have hsK : k t = (Complex.sin (u t))⁻¹ := by simp [k,ComplexFunctions.csc,one_div]
      rw [hD,hsK]
      field_simp [complex_sqrt_ne_zero hA.self_of_nhds, hcos.self_of_nhds,hU,hV]
      rw [rq]
      dsimp [ε]
      field_simp [hM]
      linear_combination -(Complex.sin (u t))⁻¹ * hMN
    · dsimp only
      rw [hm', ← h₁, ← h₂]
      have ht : (Complex.cot (u v))⁻¹ = Complex.tan (u v) := by
        rw [Complex.cot_eq_cos_div_sin,Complex.tan_eq_sin_div_cos,inv_div]
      rcases heps with h|h
      · simp only [P,r,U,V,h,k,u,w,A,D,sub_eq_add_neg,mul_inv,ht]; ring
      · simp only [P,r,U,V,h,k,u,w,A,D,sub_eq_add_neg,mul_inv,ht]; ring

end OSR.Rubi
