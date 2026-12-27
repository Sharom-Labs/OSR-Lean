module

public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsCosinePowerRealEndpoint -- shake: keep (the exporter looks up the real counterexample)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.SubstitutionDomain
public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem mul_rate {A B : ℂ → ℂ} {α β t : ℂ}
    (hA : HasDerivAt A (A t*α) t) (hB : HasDerivAt B (B t*β) t) :
    HasDerivAt (fun v => A v*B v) (A t*B t*(α+β)) t :=
  (hA.fun_mul hB).congr_deriv (by ring)

private theorem div_rate {A B : ℂ → ℂ} {α β t : ℂ}
    (hA : HasDerivAt A (A t*α) t) (hB : HasDerivAt B (B t*β) t) (hB0 : B t ≠ 0) :
    HasDerivAt (fun v => A v/B v) (A t/B t*(α-β)) t :=
  (hA.fun_div hB hB0).congr_deriv (by field_simp)

private theorem pow_rate {E : HeadInterpretation ℂ} {A : ℂ → ℂ} {α q t : ℂ}
    (hA : HasDerivAt A (A t*α) t) (h : (PowerExtension.complexWithHeads E).powDefined (A t) q) :
    HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (A v) q)
      ((PowerExtension.complexWithHeads E).pow (A t) q*(q*α)) t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  exact (K.hasDerivAt_comp_div h hA).congr_deriv (by field_simp [K.ne_zero _ _ h])

private theorem cosine_power_appell_deriv {E : HeadInterpretation ℂ}
    (H : AppellF1DerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) appellF1 (fun z => 1-z ∈ Complex.slitPlane))
    {a b e f g m p t : ℂ} (hb : b ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hm : ∃ j : ℤ, m = j) (ha : ¬ IsNonpositiveInteger (-m-p))
    (hG : (PowerExtension.complexWithHeads E).powDefined (g*Complex.cos (e+f*t)) p)
    (hX : a+b*Complex.sin (e+f*t) ≠ 0)
    (h₁ : 1-(a+b)*(a+b*Complex.sin (e+f*t))⁻¹ ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-((p-1)/2)))
    (h₂ : 1-(a-b)*(a+b*Complex.sin (e+f*t))⁻¹ ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-((p-1)/2))) :
    let s := fun v => Complex.sin (e+f*v)
    let c := fun v => Complex.cos (e+f*v)
    let X := fun v => a+b*s v
    let D := fun v => g*c v
    let U := fun v => -b*(1-s v)/(X v)
    let V := fun v => b*(1+s v)/(X v)
    let P := (PowerExtension.complexWithHeads E).pow
    let q := (p-1)/2
    HasDerivAt (fun v => g*P (D v) (p-1)*P (X v) (m+1)/(b*f*(m+p)*P (U v) q*P (V v) q) *
      appellF1 (-m-p) (-q) (-q) ((a+b)*(X v)⁻¹) ((a-b)*(X v)⁻¹)) (P (D t) p*P (X t) m) t := by
  dsimp only
  let s := fun v => Complex.sin (e+f*v)
  let c := fun v => Complex.cos (e+f*v)
  let X := fun v => a+b*s v
  let D := fun v => g*c v
  let w := fun v => (X v)⁻¹
  let U := fun v => -b*(1-s v)/(X v)
  let V := fun v => b*(1+s v)/(X v)
  let P := (PowerExtension.complexWithHeads E).pow
  let q := (p-1)/2
  let M := -m-p
  let y := fun v => g*P (D v) (p-1)*P (X v) (m+1)/(b*f*(m+p)*P (U v) q*P (V v) q)
  have K := PowerDerivativeLaws.complexWithHeads E
  have hD := K.ne_zero _ _ hG
  have hx : X t ≠ 0 := hX
  have hc : c t ≠ 0 := right_ne_zero_of_mul hD
  have hM : m+p ≠ 0 := fun e => ha ⟨0, by simpa using (show -m-p=0 by linear_combination -e)⟩
  have eU : U t = 1-(a+b)*w t := by dsimp only [U,w]; have hx : X t ≠ 0 := hX; field_simp [hx]; dsimp only [X]; ring
  have eV : V t = 1-(a-b)*w t := by dsimp only [V,w]; have hx : X t ≠ 0 := hX; field_simp [hx]; dsimp only [X]; ring
  have hsq : s t ^ 2 + c t ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hu : 1-s t ≠ 0 := by
    intro h
    have h' : s t = 1 := (sub_eq_zero.mp h).symm
    rw [h', one_pow, add_eq_left] at hsq
    exact (pow_ne_zero 2 hc) hsq
  have hv : 1+s t ≠ 0 := by
    intro h
    have h' : s t = -1 := eq_neg_of_add_eq_zero_right h
    rw [h'] at hsq
    norm_num at hsq
    exact hc hsq
  have hθ : HasDerivAt (fun v : ℂ => e+f*v) f t := by
    simpa [add_comm,id] using ((hasDerivAt_id t).const_mul f).const_add e
  have ds : HasDerivAt s (c t*f) t := (Complex.hasDerivAt_sin _).comp t hθ
  have dc : HasDerivAt c (-s t*f) t := (Complex.hasDerivAt_cos _).comp t hθ
  let α := -s t*f/c t
  let β := b*c t*f/X t
  let γ := -(c t*f)/(1-s t)
  let δ := c t*f/(1+s t)
  have dX : HasDerivAt X (X t*β) t := ((ds.const_mul b).const_add a).congr_deriv (by dsimp only [β]; field_simp [hx])
  have dD : HasDerivAt D (D t*α) t := (dc.const_mul g).congr_deriv (by dsimp only [D,α]; field_simp [hc])
  have dU₀ : HasDerivAt (fun v => -b*(1-s v)) ((-b*(1-s t))*γ) t :=
    ((ds.const_sub 1).const_mul (-b)).congr_deriv (by dsimp only [γ]; field_simp [hu])
  have dV₀ : HasDerivAt (fun v => b*(1+s v)) ((b*(1+s t))*δ) t :=
    ((ds.const_add 1).const_mul b).congr_deriv (by dsimp only [δ]; field_simp [hv])
  have dU : HasDerivAt U (U t*(γ-β)) t := div_rate dU₀ dX hX
  have dV : HasDerivAt V (V t*(δ-β)) t := div_rate dV₀ dX hX
  have hs : γ+δ = 2*α := by
    dsimp only [γ,δ,α]
    field_simp [hu,hv,hc]
    linear_combination -2*s t*hsq
  have dw : HasDerivAt w (-β*w t) t := (dX.inv hX).congr_deriv (by dsimp [w]; field_simp)
  have hP := PowerAlgebraLaws.complex_with_heads E
  have hpw (z : ℂ) (hz : z ≠ 0) (h : z ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q)) :
      (PowerExtension.complexWithHeads E).powDefined z q := by
    rcases h with h | ⟨n,hn⟩
    · exact .inl h
    · have e : q = (n : ℤ) := by push_cast; linear_combination -hn
      rw [e]; exact K.int_defined _ _ hz
  have hU' := hpw (U t) (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hu) hx) (eU ▸ h₁)
  have hV' := hpw (V t) (div_ne_zero (mul_ne_zero hb hv) hx) (eV ▸ h₂)
  obtain ⟨i,rfl⟩ := hm
  have hX' := K.int_defined _ i hX
  have dD' : HasDerivAt (fun v => g*P (D v) (p-1)) ((g*P (D t) (p-1))*((p-1)*α)) t :=
    ((pow_rate dD (K.defined_sub_one hG)).const_mul g).congr_deriv (by ring)
  have dU' : HasDerivAt (fun v => b*f*((i:ℂ)+p)*P (U v) q)
      ((b*f*((i:ℂ)+p)*P (U t) q)*(q*(γ-β))) t :=
    ((pow_rate dU hU').const_mul (b*f*((i:ℂ)+p))).congr_deriv (by ring)
  have dN := mul_rate dD' (pow_rate dX (K.defined_add_one hX'))
  have dQ := mul_rate dU' (pow_rate dV hV')
  have hDen := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) hM) (hP.ne_zero _ _ hU')) (hP.ne_zero _ _ hV')
  have dy : HasDerivAt y (M*(-β*y t)) t := by
    refine (div_rate dN dQ hDen).congr_deriv ?_
    change y t * ((p-1)*α+((i:ℂ)+1)*β-(q*(γ-β)+q*(δ-β))) = _
    dsimp only [M,q]
    linear_combination -y t*((p-1)/2)*hs
  refine (H.hasDerivAt_mul_left (w := w) (b₁ := -q) (b₂ := -q) ha h₁ h₂ dy dw (by ring)).congr_deriv ?_
  rw [← eU,← eV]
  simp only [neg_neg]
  change M*(-β*y t)*(P (U t) q*P (V t) q) = P (D t) p*P (X t) (i:ℂ)
  have hDpow := K.pow_sub_one p hD
  have hXpow := K.pow_add_one (i:ℂ) hX
  change P (D t) (p-1) = P (D t) p / D t at hDpow
  change P (X t) ((i:ℂ)+1) = P (X t) (i:ℂ)*X t at hXpow
  dsimp only [y,M,β]
  rw [hDpow,hXpow]
  have hneg : -(i:ℂ)-p = -((i:ℂ)+p) := by ring
  rw [hneg]
  have hA : P (U t) q ≠ 0 := hP.ne_zero _ _ hU'
  have hB : P (V t) q ≠ 0 := hP.ne_zero _ _ hV'
  generalize P (D t) p = z
  generalize P (U t) q = u at hA ⊢
  generalize P (V t) q = v at hB ⊢
  dsimp only [D]
  field_simp [hM, hx, hb, hf, hg, hc, hA, hB]


namespace CosinePowerAppellExpr

def angle : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
def sineAffine : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin angle))
def argument (first : Bool) : Expr :=
  .app2 .mul ((if first then Expr.app2 .add else Expr.app2 .sub) (.var "a") (.var "b")) (.pow sineAffine (.int (-1)))
def cut (first : Bool) : Expr := .app2 .sub (.int 1) (argument first)

end CosinePowerAppellExpr

/-- The printed Appell form on the two principal branches. -/
def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [CosinePowerAppellExpr.cut true, CosinePowerAppellExpr.cut false] }

def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads

private theorem cosine_appell_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      R.x R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hc hF
  generalize ea : env "a" = a, eb : env "b" = b, ee : env "e" = e, ef : env "f" = f at *
  obtain ⟨hab, _, _, _, _, hf, _, _, hb⟩ := hc
  have hp : a+b ≠ 0 := fun h => hab.2 (by linear_combination (a-b)*h)
  have hm : a-b ≠ 0 := fun h => hab.2 (by linear_combination (a+b)*h)
  have hX := hF.2.mono (fun v hv => K.ne_zero _ _ hv)
  have hk := (((sine_hasNonzeroDerivativeNear hf t).const_mul hb).const_add a).inv hX
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.mem_nil_iff, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨hX.mono fun v hv => ?_, ?_⟩
    · simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument,
        CosinePowerAppellExpr.sineAffine, CosinePowerAppellExpr.angle, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ea, eb, ee, ef, hv, intValue?_neg_one_complex]
    · refine ((hk.const_mul (neg_ne_zero.mpr hp)).const_add 1).congr fun v => ?_
      simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument,
        CosinePowerAppellExpr.sineAffine, CosinePowerAppellExpr.angle, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, K.pow_neg_one, ea, eb, ee, ef]; ring
  · refine ⟨hX.mono fun v hv => ?_, ?_⟩
    · simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument,
        CosinePowerAppellExpr.sineAffine, CosinePowerAppellExpr.angle, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ea, eb, ee, ef, hv, intValue?_neg_one_complex]
    · refine ((hk.const_mul (neg_ne_zero.mpr hm)).const_add 1).congr fun v => ?_
      simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument,
        CosinePowerAppellExpr.sineAffine, CosinePowerAppellExpr.angle, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, K.pow_neg_one, ea, eb, ee, ef]; ring

private theorem cosine_appell_result (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads)
    (env : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hbody : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body)
    (hc₁ : ∀ᶠ v in 𝓝 t,
      1-(env "a"+env "b")*(env "a"+env "b"*Complex.sin (env "e"+env "f"*v))⁻¹ ∈ Complex.slitPlane ∨
        IsNonpositiveInteger (-((env "p"-1)/2)))
    (hc₂ : ∀ᶠ v in 𝓝 t,
      1-(env "a"-env "b")*(env "a"+env "b"*Complex.sin (env "e"+env "f"*v))⁻¹ ∈ Complex.slitPlane ∨
        IsNonpositiveInteger (-((env "p"-1)/2))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.result) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.result)
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" t) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body) t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := AppellF1DerivativeLaws.complex (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads]) hE
  simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, H.head, H.dom, FieldInterpretation.toInt?_eq, intValue?_eq_some_iff,
    intValue?_neg_one_complex, K.pow_two, K.pow_neg_one, sub_eq_add_neg, neg_mul] at hc hbody ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at hc hbody hc₁ hc₂ ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ← sub_eq_add_neg] at hc hbody ⊢
  obtain ⟨_,hm,_,hpar,hg,hf,_,_,hb⟩ := hc
  have hA : ¬ IsNonpositiveInteger (-m-p) := by
    rintro ⟨n,hn⟩
    have he : m+p+1 = ((n+1 : ℕ) : ℂ) := by push_cast; linear_combination -hn
    rcases hpar with h | h | h
    · exact h ((n : ℤ)+1) (by push_cast at he ⊢; exact he)
    · have hre := congrArg Complex.re he
      simp at hre
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
      linarith [h.2.2]
    · have hre := congrArg Complex.re (h.trans he)
      simp at hre
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have hMp : m+p ≠ 0 := fun h => hA ⟨0, by simpa using (show -m-p=0 by linear_combination -h)⟩
  have hR := hbody.2.mono fun v hv => K.ne_zero _ _ hv
  have key (v : ℂ) (hv : a+b*Complex.sin (e+f*v) ≠ 0) :
      -(b*(1-Complex.sin (e+f*v))*(a+b*Complex.sin (e+f*v))⁻¹) =
        1-(a+b)*(a+b*Complex.sin (e+f*v))⁻¹ ∧
      b*(1+Complex.sin (e+f*v))*(a+b*Complex.sin (e+f*v))⁻¹ =
        1-(a-b)*(a+b*Complex.sin (e+f*v))⁻¹ := by
    generalize Complex.sin (e+f*v) = z at hv ⊢
    constructor <;> field_simp [hv] <;> ring
  constructor
  · simp only [← Filter.eventually_and]
    filter_upwards [hbody.1,hbody.2,hR,hc₁,hc₂] with v hG hX hx h₁ h₂
    obtain ⟨e₁,e₂⟩ := key v hx
    have hg' := K.defined_sub_one hG
    have hx' := K.defined_add_one hX
    have hcos : Complex.cos (e+f*v) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ hG)
    have hs : Complex.sin (e+f*v)^2 + Complex.cos (e+f*v)^2 = 1 := Complex.sin_sq_add_cos_sq _
    have nz₁ : 1-Complex.sin (e+f*v) ≠ 0 := by
      intro hz
      rw [(sub_eq_zero.mp hz).symm, one_pow, add_eq_left] at hs
      exact (pow_ne_zero 2 hcos) hs
    have nz₂ : 1+Complex.sin (e+f*v) ≠ 0 := by
      intro hz
      rw [eq_neg_of_add_eq_zero_right hz] at hs
      norm_num at hs
      exact hcos hs
    have hpw (z : ℂ) (hz : z ≠ 0) (h : z ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-((p-1)/2))) :
        (PowerExtension.complexWithHeads E).powDefined z ((p-1)*2⁻¹) := by
      rcases h with h | ⟨n,hn⟩
      · exact .inl h
      · have eq : (p-1)*2⁻¹ = (n : ℤ) := by push_cast; rw [← div_eq_mul_inv]; linear_combination -hn
        rw [eq]; exact K.int_defined _ _ hz
    have hU := hpw _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb nz₁) (inv_ne_zero hx))) (e₁ ▸ h₁)
    have hV := hpw _ (mul_ne_zero (mul_ne_zero hb nz₂) (inv_ne_zero hx)) (e₂ ▸ h₂)
    have P := PowerAlgebraLaws.complex_with_heads E
    have hL := P.ne_zero _ _ hU
    have hM := P.ne_zero _ _ hV
    have hAB : -((p-1)/2) = (1-p)*2⁻¹ := by ring
    rw [hAB] at h₁ h₂
    have hApp : AppellF1Domain (fun z => 1-z ∈ Complex.slitPlane) (-p-m) ((1-p)*2⁻¹) ((1-p)*2⁻¹)
        (1-p-m) ((a+b)*(a+b*Complex.sin (e+f*v))⁻¹) ((a-b)*(a+b*Complex.sin (e+f*v))⁻¹) :=
      ⟨by ring, by rwa [show -p-m = -m-p by ring], h₁,h₂⟩
    repeat' first
      | exact hg'
      | exact hx'
      | exact hb
      | exact hf
      | exact hx
      | exact hMp
      | exact hL
      | exact hM
      | exact hU
      | exact hV
      | exact hApp
      | apply And.intro
      | apply Or.inl
  · have hd := cosine_power_appell_deriv H hb hf hg hm hA hbody.1.self_of_nhds hR.self_of_nhds
      hc₁.self_of_nhds hc₂.self_of_nhds
    convert hd using 1
    funext v
    dsimp only
    rw [show -m-p = -p-m by ring, show -((p-1)/2) = (1-p)*2⁻¹ by ring]
    simp only [div_eq_mul_inv, neg_mul, mul_inv_rev]

/-- Instance: `a = i`, `b = f = g = 1`, `e = x = 0`, `m = -1`, `p = 1/2`;
the two cut expressions are `i` and `-i`. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts]) appellF1_allHeadsHaveMeaning_complex
    (fun E _ => cosine_appell_cuts_thin E) fun E hE env hc t hbody hcut => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument,
    CosinePowerAppellExpr.sineAffine, CosinePowerAppellExpr.angle, evalWithPowers, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hcut
  exact cosine_appell_result E hE env t hc hbody (hcut.1.mono fun _ h => .inl h) (hcut.2.mono fun _ h => .inl h)


def cosineAppellExponent : Expr :=
  .app2 .mul (.app2 .sub (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))

/-- If `(p-1)/2` is a nonnegative integer the Appell series terminates in both arguments.
There are then no cut exclusions. -/
def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating : CalculusRule :=
  { rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "Terminating"
    conditions := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions ++ [.int cosineAppellExponent, .ge cosineAppellExponent (.int 0)] }

def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.heads : List HeadSemantics := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads

/-- Instance: `a = 3`, `b = f = g = 1`, `e = x = 0`, `p = 3`, `m = -4`.
The first Appell argument is `4/3`, but the series terminates. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating_holds_complex :
    rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.x
    rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.conditions rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.body rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating.result
  intro env hc t hbody
  have hOriginal : ∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c := fun c h => hc c (List.mem_append_left _ h)
  have hInt := hc (.int cosineAppellExponent) (List.mem_append_right _ (by simp))
  have hGe := hc (.ge cosineAppellExponent (.int 0)) (List.mem_append_right _ (by simp))
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [cosineAppellExponent, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex,
    intValue?_eq_some_iff, K.pow_neg_one, ← div_eq_mul_inv] at hInt hGe
  obtain ⟨i,hi⟩ := hInt
  have hre := congrArg Complex.re ((div_eq_iff (by norm_num)).1 hi)
  simp [Complex.mul_re] at hre
  have hn : 0 ≤ i := by
    have h : 1 ≤ (env "p").re := by
      rcases hGe with h | h
      · exact h.2.le
      · have hr := congrArg Complex.re h
        simp at hr
        linarith
    have : (0 : ℝ) ≤ i := by linarith
    exact_mod_cast this
  have hpol : IsNonpositiveInteger (-((env "p"-1)/2)) :=
    ⟨i.toNat, by rw [hi, ← Int.cast_natCast, Int.toNat_of_nonneg hn]⟩
  exact cosine_appell_result E hE env t hOriginal hbody
    (.of_forall fun _ => .inr hpol) (.of_forall fun _ => .inr hpol)


private def cosineComplexSample (a p m : ℂ) (s : String) : ℂ :=
  if s = "a" then a else if s = "p" then p else if s = "m" then m else if s = "e" then 0 else 1

private theorem complex_half_not_int (j : ℤ) : (1/2 : ℂ) ≠ j := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr
  rcases le_or_gt j 0 with hj | hj
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    linarith
  · have hj' : 1 ≤ j := by omega
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
    linarith

private theorem cosine_half_sample_conditions (E : HeadInterpretation ℂ) {a : ℂ}
    (ha : a ≠ 0) (ha' : a^2 ≠ 1) :
    ∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (cosineComplexSample a (1/2) (-1)) c := by
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm]
  read_rule
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, K.pow_two, intValue?_two_complex, intValue?_eq_some_iff,
    cosineComplexSample, ha, sub_ne_zero.mpr ha', ← sub_eq_add_neg, complex_half_not_int]

private theorem cosine_complex_sample_body (E : HeadInterpretation ℂ) {a p : ℂ} (ha : a ≠ 0) (m : ℤ) :
    ∀ᶠ v : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (cosineComplexSample a p m) "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body := by
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm]
  read_rule
  simp only [cosineComplexSample, String.reduceEq, ite_true, ite_false, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, one_mul, zero_add]
  have hcos : ∀ᶠ v : ℂ in 𝓝 0, Complex.cos v ∈ Complex.slitPlane :=
    Complex.continuous_cos.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hcon : Continuous (fun v : ℂ => a+Complex.sin v) := by fun_prop
  have hs : ∀ᶠ v : ℂ in 𝓝 0, a + Complex.sin v ≠ 0 :=
    hcon.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using ha))
  exact (hcos.and hs).mono fun v hv => ⟨.inl hv.1,(PowerDerivativeLaws.complexWithHeads E).int_defined _ m hv.2⟩

/-- At `a = 3`, `p = 1/2`, `m = -1`, `b = f = g = 1`, `e = x = 0`, the
first Appell argument lies on its cut and the corresponding series does not terminate. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm_not_holds_complex :
    ¬ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  intro ⟨hs,h⟩
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads hs
  have hR : AntiderivativeHoldsForAllExponents _ _ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.x rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.result := h E hE
  let env := cosineComplexSample 3 (1/2) (-1)
  have hb := cosine_complex_sample_body E (a := 3) (p := 1/2) (by norm_num) (-1)
  have hc := cosine_half_sample_conditions E (a := 3) (by norm_num) (by norm_num)
  have bad := (hR env hc 0 (by simpa only [env, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, Int.cast_neg, Int.cast_one] using hb)).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := AppellF1DerivativeLaws.complex (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads]) hE
  simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    H.dom, K.pow_neg_one, env, cosineComplexSample, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex] at bad
  have hhead := hE Heads.appellF1 (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hd := (hhead _).2.mp bad.2.2
  norm_num [AppellF1Domain, Complex.mem_slitPlane_iff, IsNonpositiveInteger,
    Complex.inv_re, Complex.inv_im, Complex.mul_re, Complex.mul_im, Complex.normSq] at hd
  obtain ⟨n,hn⟩ := hd.2
  have hr := congrArg Complex.re hn
  norm_num [Complex.inv_re, Complex.inv_im, Complex.mul_re, Complex.mul_im, Complex.normSq] at hr
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith


theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℂ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body ∧
        ∀ z ∈ R.offCutComplex, evalWithPowers I P (Function.update env R.x v) z ∈ Complex.slitPlane := by
  let env := cosineComplexSample Complex.I (1/2) (-1)
  refine ⟨env, cosine_half_sample_conditions E Complex.I_ne_zero (by rw [Complex.I_sq]; norm_num), ?_⟩
  have hb := cosine_complex_sample_body E (a := Complex.I) (p := 1/2) Complex.I_ne_zero (-1)
  have hc (d : ℂ) (hd : 1-(Complex.I+d)*Complex.I⁻¹ ∈ Complex.slitPlane) :
      ∀ᶠ v : ℂ in 𝓝 0, 1-(Complex.I+d)*(Complex.I+Complex.sin v)⁻¹ ∈ Complex.slitPlane := by
    have hf : ContinuousAt (fun v => Complex.I+Complex.sin v) 0 := by fun_prop
    have h : ContinuousAt (fun v => 1-(Complex.I+d)*(Complex.I+Complex.sin v)⁻¹) 0 :=
      continuousAt_const.sub (continuousAt_const.mul (hf.inv₀ (by simp [Complex.I_ne_zero])))
    exact h.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simpa using hd))
  have h₁ := hc 1 (by norm_num [Complex.inv_I, Complex.mem_slitPlane_iff, Complex.mul_im])
  have h₂ := hc (-1) (by norm_num [Complex.inv_I, Complex.mem_slitPlane_iff, Complex.mul_im])
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm] at hb ⊢
  filter_upwards [hb,h₁,h₂] with v hv h1 h2
  refine ⟨by simpa only [env, Int.cast_neg,Int.cast_one] using hv, ?_⟩
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl <;>
    simpa [CosinePowerAppellExpr.cut, CosinePowerAppellExpr.argument, CosinePowerAppellExpr.sineAffine,
      CosinePowerAppellExpr.angle, evalWithPowers, K.pow_neg_one, env, cosineComplexSample,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, sub_eq_add_neg] using ‹_›

theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating_applies_complex (E : HeadInterpretation ℂ) :
    let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℂ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body := by
  let env := cosineComplexSample 3 3 (-4)
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨env, ?_, ?_⟩
  · simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, List.cons_append, List.nil_append]
    read_rule
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, K.pow_two, K.pow_neg_one, cosineAppellExponent, intValue?_two_complex,
      intValue?_neg_one_complex, intValue?_eq_some_iff, env, cosineComplexSample]
  · have hb := cosine_complex_sample_body E (a := 3) (p := 3) (by norm_num) (-4)
    simpa only [env, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormTerminating, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, Int.cast_neg, Int.cast_ofNat] using hb

end OSR.Rubi
