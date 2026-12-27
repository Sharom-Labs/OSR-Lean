module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules013To014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem isotropic_arg_hasDerivAt {T U : ℂ → ℂ} {h k s t : ℂ}
    (hh : h ≠ 0) (hT : T t ≠ 0) (dt : HasDerivAt T (s*U t) t)
    (du : HasDerivAt U (-s*T t) t) (hsq : T t ^ 2 + U t ^ 2 = 1) :
    HasDerivAt (fun x => (h*T x + k*U x)/(2*h*T x)) (-k*s/(2*h*T t^2)) t := by
  refine (((dt.const_mul h).fun_add (du.const_mul k)).fun_div
    (dt.const_mul (2*h)) (mul_ne_zero (mul_ne_zero two_ne_zero hh) hT)).congr_deriv ?_
  field_simp
  linear_combination (-k*s) * hsq

private theorem isotropic_trig_hypergeom_deriv (E : HeadInterpretation ℂ) {T U : ℂ → ℂ} {h k s n t : ℂ}
    (hh : h ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0) (hiso : h^2+k^2=0)
    (hn : ¬IsNonpositiveInteger n) (hn0 : n ≠ 0)
    (dt : HasDerivAt T (s*U t) t) (du : HasDerivAt U (-s*T t) t)
    (hsq : T t ^ 2 + U t ^ 2 = 1)
    (hT : (PowerExtension.complexWithHeads E).powDefined (T t) (-n))
    (hA : (PowerExtension.complexWithHeads E).powDefined (h*T t+k*U t) n)
    (hcut : 1 - (h*T t+k*U t)/(2*h*T t) ∈ Complex.slitPlane) :
    let A := fun v => h*T v+k*U v
    let Z := fun v => A v/(2*h*T v)
    HasDerivAt (fun v => (k/(2*h*s*n)) * (A v^n * T v^(-n)) *
      hypergeometric2F1 1 n (n+1) (Z v)) (T t^(-n)*A t^n) t := by
  dsimp only
  let A := fun v => h*T v+k*U v
  let z := fun v => A v/(2*h*T v)
  let Y := fun v => A v^n * T v^(-n)
  let K := PowerDerivativeLaws.complexWithHeads E
  have ht0 := K.ne_zero _ _ hT
  have ha0 : A t ≠ 0 := K.ne_zero _ _ hA
  have hz0 : z t ≠ 0 := div_ne_zero ha0 (mul_ne_zero (mul_ne_zero two_ne_zero hh) ht0)
  let zd := -k*s/(2*h*T t^2)
  let R := Y t*(zd/z t)
  have dz : HasDerivAt z zd t := isotropic_arg_hasDerivAt hh ht0 dt du hsq
  have eR : zd/z t = -k*s/(A t*T t) := by dsimp only [zd, z]; field_simp
  have dA := (dt.const_mul h).fun_add (du.const_mul k)
  have dy : HasDerivAt Y (n*R) t := by
    refine ((K.hasDerivAt_comp_div (f := A) hA dA).fun_mul (K.hasDerivAt_comp_div hT dt)).congr_deriv ?_
    change n*A t^n*(h*(s*U t) + k*(-s*T t))/A t * T t^(-n) +
      A t^n * (-n * T t^(-n) * (s*U t) / T t) = _
    dsimp only [R,Y]; rw [eR]
    field_simp
    dsimp only [A]
    linear_combination (-(h*T t+k*U t)^n * T t^(-n) * k) * hsq
  have eY : Y t*zd = R*z t := by dsimp only [R]; field_simp
  have main := hasDerivAt_mul_hypergeometric2F1_complex (p := (-1 : ℂ)) (z := z) hn (.inl hcut) dy dz eY
  have hb0 := Complex.slitPlane_ne_zero hcut
  have hzB : z t*(1-z t)=1/(4*T t^2) := by
    dsimp only [z,A]; field_simp
    linear_combination (-4*(U t)^2)*hiso + 4*h^2*hsq
  have ek : zd/z t/(1-z t) = 2*h*s/k := by
    rw [div_div, hzB]
    dsimp only [zd]
    field_simp
    linear_combination -4 * hiso
  refine ((main.const_mul (k/(2*h*s*n))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change _ = _ * (Y v * hypergeometric2F1 n (-(-1)) (n+1) (z v))
    rw [neg_neg, hypergeometric2F1_symm (a := n) (b := 1) (c := n+1) _ (.inr rfl)]
    dsimp only [Y,z,A]; ring
  · change k/(2*h*s*n)*(n*R*(1-z t)^(-1 : ℂ)) = _
    rw [Complex.cpow_neg, Complex.cpow_one]
    dsimp only [R,Y]
    rw [show n*(A t^n*T t^(-n)*(zd/z t))*(1-z t)⁻¹ = n*(A t^n*T t^(-n))*(zd/z t/(1-z t)) by
      simp only [div_eq_mul_inv]; ring, ek]
    field_simp
    ring

def isotropicSinCut : Expr :=
  let u := Expr.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
  .app2 .sub (.int 1) (.app2 .div (.app2 .add (.app2 .mul (.var "a") (.app1 .cos u))
    (.app2 .mul (.var "b") (.app1 .sin u)))
    (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app1 .sin u)))

/-- Rubi's hypergeometric primitive off the pullback of the cut of its argument. -/
def rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm with
    id := "integration.rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts"
    offCutComplex := [isotropicSinCut] }

noncomputable def rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm.heads

private theorem isotropicSinCut_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  simp only [rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts, List.mem_singleton] at hB
  subst B
  have K := PowerDerivativeLaws.complexWithHeads E
  have hh := hc _ (List.mem_of_getElem? (i := 6) rfl)
  have hk := hc _ (List.mem_of_getElem? (i := 5) rfl)
  have hs := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hh hk hs
  let V := fun z => env "c" + env "d" * z
  let T := fun z => Complex.sin (V z)
  let U := fun z => Complex.cos (V z)
  have hT : ∀ᶠ v in 𝓝 t, T v ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts, rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv
    exact K.ne_zero _ _ hv.1
  refine ⟨hT.mono fun v hv => ?_, ?_⟩
  · simpa [isotropicSinCut, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, hh, T, V] using hv
  · refine ⟨fun v => -(-env "a"*(env "d")/(2*env "b"*T v^2)), ?_⟩
    filter_upwards [nhdsWithin_le_nhds hT] with v hv
    have dV : HasDerivAt V (env "d") v := by
      simpa [V] using ((hasDerivAt_id' v).const_mul (env "d")).const_add (env "c")
    have dT : HasDerivAt T ((env "d")*U v) v := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_sin _).comp v dV
    have dU : HasDerivAt U (-(env "d")*T v) v := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_cos _).comp v dV
    have hsq : T v^2+U v^2=1 := by simp [T,U,add_comm, Complex.sin_sq_add_cos_sq]
    have hd := (isotropic_arg_hasDerivAt hh hv dT dU hsq (k := env "a")).const_sub 1
    refine ⟨?_, neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) (by simpa using hs))
      (mul_ne_zero (mul_ne_zero two_ne_zero hh) (pow_ne_zero 2 hv)))⟩
    convert hd using 1
    funext z
    simp [isotropicSinCut, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      V,T,U,add_comm]

/-- Instance: `a=1, b=i, d=1, n=1/2, m=-1/2, c=π/2, x=0`; the argument of `₂F₁` is `1/2`. -/
theorem rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨isotropicSinCut_thin E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" R.conditions (undefinedOnBranchCutsOf R.body R.offCutComplex) R.result
  intro env hc t hF
  let K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads)
    (by simp [rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads, rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm.heads]) hE
  have he : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a,b,c,z] = hypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a,b,c,z] ↔
      Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane) a b c z := H.dom
  have hn := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E)
    R.body R.offCutComplex (env := Function.update env "x" v)).1 hv
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  simp [R,rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts,rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm,isotropicSinCut,ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_eq_some_iff, intValue?_neg_one_complex] at hc hn ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hm, ⟨_, hab⟩, hN, hs0, hm0, ha, hb⟩ := hc
  obtain rfl : m = -n := eq_neg_of_add_eq_zero_left hm
  have hn0 : n ≠ 0 := fun e => hm0 (by simp [e])
  have hN' : ¬IsNonpositiveInteger n := by
    rintro ⟨N, h⟩
    exact hN (-N) (by push_cast; exact h)
  obtain ⟨⟨hT,hA⟩, _, hZ⟩ := hn
  let V := fun z => c+d*z
  let T := fun z => Complex.sin (V z)
  let U := fun z => Complex.cos (V z)
  let A := fun z => a*Complex.cos (V z)+b*Complex.sin (V z)
  let Z := fun z => A z/(2*b*T z)
  have ht0 : ∀ᶠ v in 𝓝 t, T v ≠ 0 := hT.mono fun v hv => K.ne_zero _ _ hv
  have ez (v : ℂ) (hv : T v ≠ 0) : (b+a*(U v/T v))*(b⁻¹*2⁻¹)=Z v := by
    dsimp only [Z,A,T,U] at hv ⊢
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have hp : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (T v) n :=
      hT.mono fun v hv => by
        change T v ∈ Complex.slitPlane ∨ T v ≠ 0 ∧ (∃ j : ℤ, n = j)
        change T v ∈ Complex.slitPlane ∨ T v ≠ 0 ∧ (∃ j : ℤ, -n = j) at hv
        exact hv.imp id (fun ⟨h, j, e⟩ => ⟨h, -j, by push_cast; linear_combination -e⟩)
    have hP := ht0.mono fun v hv (hz : (PowerExtension.complexWithHeads E).pow (T v) n = 0) =>
      hv ((Complex.cpow_eq_zero_iff _ _).1 hz).1
    have hzdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane)
        1 n (n+1) ((b+a*(U v/T v))*(b⁻¹*2⁻¹)) := by
      filter_upwards [hZ, ht0] with v hv ht
      rw [ez v ht]
      exact .inl ⟨rfl, hN', .inl hv⟩
    have hden : ∀ᶠ v in 𝓝 t, (((b ≠ 0 ∧ d ≠ 0) ∧ n ≠ 0) ∧
        (PowerExtension.complexWithHeads E).pow (T v) n ≠ 0) ∨
        (PowerExtension.complexWithHeads E).powDefined
          (2*b*d*n*(PowerExtension.complexWithHeads E).pow (T v) n) (-1) :=
      hP.mono fun v hv => .inl ⟨⟨⟨hb,hs0⟩,hn0⟩,hv⟩
    simp only [Complex.cot]
    repeat' first | assumption | apply And.intro
    exact .inl hb
  · have dV : HasDerivAt V d t := by simpa [V] using ((hasDerivAt_id' t).const_mul d).const_add c
    have dT : HasDerivAt T (d*U t) t := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_sin _).comp t dV
    have dU : HasDerivAt U (-(d)*T t) t := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_cos _).comp t dV
    have hsq : T t^2+U t^2=1 := by simp [T,U,add_comm, Complex.sin_sq_add_cos_sq]
    have hAe (v : ℂ) : b*T v+a*U v = A v := by simp [A,T,U,add_comm]
    have main := isotropic_trig_hypergeom_deriv E hb ha (s := d) (by simpa using hs0)
      (by linear_combination hab) hN' hn0 dT dU hsq hT.self_of_nhds ((hAe t).symm ▸ hA.self_of_nhds)
      (show 1-(b*T t+a*U t)/(2*b*T t) ∈ Complex.slitPlane by rw [hAe]; exact hZ.self_of_nhds)
    refine (main.congr_of_eventuallyEq (ht0.mono fun v ht => ?_)).congr_deriv ?_
    · change (a) * A v^n * ((T v^n)⁻¹*(n⁻¹*(d⁻¹*(b⁻¹*2⁻¹)))) *
          hypergeometric2F1 1 n (n+1) ((b+a*(U v/T v))*(b⁻¹*2⁻¹)) = _
      dsimp only
      rw [ez v ht, hAe, Complex.cpow_neg]
      change _ = a/(2*b*(d)*n)*(A v^n*(T v^n)⁻¹)*hypergeometric2F1 1 n (n+1) (Z v)
      simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, neg_mul, mul_neg]
      ring
    · dsimp only
      rw [hAe]
      rfl

def isotropicCosCut : Expr :=
  let u := Expr.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
  .app2 .sub (.int 1) (.app2 .div (.app2 .add (.app2 .mul (.var "a") (.app1 .cos u))
    (.app2 .mul (.var "b") (.app1 .sin u)))
    (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .cos u)))

/-- Rubi's hypergeometric primitive off the pullback of the cut of its argument. -/
def rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm with
    id := "integration.rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts"
    offCutComplex := [isotropicCosCut] }

noncomputable def rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm.heads

private theorem isotropicCosCut_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  simp only [rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts, List.mem_singleton] at hB
  subst B
  have K := PowerDerivativeLaws.complexWithHeads E
  have hh := hc _ (List.mem_of_getElem? (i := 5) rfl)
  have hk := hc _ (List.mem_of_getElem? (i := 6) rfl)
  have hs := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hh hk hs
  let V := fun z => env "c" + env "d" * z
  let T := fun z => Complex.cos (V z)
  let U := fun z => Complex.sin (V z)
  have hT : ∀ᶠ v in 𝓝 t, T v ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts, rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv
    exact K.ne_zero _ _ hv.1
  refine ⟨hT.mono fun v hv => ?_, ?_⟩
  · simpa [isotropicCosCut, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, hh, T, V] using hv
  · refine ⟨fun v => -(-env "b"*(-env "d")/(2*env "a"*T v^2)), ?_⟩
    filter_upwards [nhdsWithin_le_nhds hT] with v hv
    have dV : HasDerivAt V (env "d") v := by
      simpa [V] using ((hasDerivAt_id' v).const_mul (env "d")).const_add (env "c")
    have dT : HasDerivAt T ((-env "d")*U v) v := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_cos _).comp v dV
    have dU : HasDerivAt U (-(-env "d")*T v) v := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_sin _).comp v dV
    have hsq : T v^2+U v^2=1 := by simp [T,U,add_comm, Complex.sin_sq_add_cos_sq]
    have hd := (isotropic_arg_hasDerivAt hh hv dT dU hsq (k := env "b")).const_sub 1
    refine ⟨?_, neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) (by simpa using hs))
      (mul_ne_zero (mul_ne_zero two_ne_zero hh) (pow_ne_zero 2 hv)))⟩
    convert hd using 1
    funext z
    simp [isotropicCosCut, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      V,T,U,add_comm]

/-- Instance: `a=1, b=i, d=1, n=1/2, m=-1/2, c=0, x=0`; the argument of `₂F₁` is `1/2`. -/
theorem rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨isotropicCosCut_thin E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" R.conditions (undefinedOnBranchCutsOf R.body R.offCutComplex) R.result
  intro env hc t hF
  let K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads)
    (by simp [rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.heads, rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm.heads]) hE
  have he : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a,b,c,z] = hypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a,b,c,z] ↔
      Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane) a b c z := H.dom
  have hn := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E)
    R.body R.offCutComplex (env := Function.update env "x" v)).1 hv
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  simp [R,rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts,rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm,isotropicCosCut,ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_eq_some_iff, intValue?_neg_one_complex] at hc hn ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hm, ⟨_, hab⟩, hN, hs0, hm0, ha, hb⟩ := hc
  obtain rfl : m = -n := eq_neg_of_add_eq_zero_left hm
  have hn0 : n ≠ 0 := fun e => hm0 (by simp [e])
  have hN' : ¬IsNonpositiveInteger n := by
    rintro ⟨N, h⟩
    exact hN (-N) (by push_cast; exact h)
  obtain ⟨⟨hT,hA⟩, _, hZ⟩ := hn
  let V := fun z => c+d*z
  let T := fun z => Complex.cos (V z)
  let U := fun z => Complex.sin (V z)
  let A := fun z => a*Complex.cos (V z)+b*Complex.sin (V z)
  let Z := fun z => A z/(2*a*T z)
  have ht0 : ∀ᶠ v in 𝓝 t, T v ≠ 0 := hT.mono fun v hv => K.ne_zero _ _ hv
  have ez (v : ℂ) (hv : T v ≠ 0) : (a+b*(U v/T v))*(a⁻¹*2⁻¹)=Z v := by
    dsimp only [Z,A,T,U] at hv ⊢
    field_simp
  refine ⟨?_, ?_⟩
  · have hp : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (T v) n :=
      hT.mono fun v hv => by
        change T v ∈ Complex.slitPlane ∨ T v ≠ 0 ∧ (∃ j : ℤ, n = j)
        change T v ∈ Complex.slitPlane ∨ T v ≠ 0 ∧ (∃ j : ℤ, -n = j) at hv
        exact hv.imp id (fun ⟨h, j, e⟩ => ⟨h, -j, by push_cast; linear_combination -e⟩)
    have hP := ht0.mono fun v hv (hz : (PowerExtension.complexWithHeads E).pow (T v) n = 0) =>
      hv ((Complex.cpow_eq_zero_iff _ _).1 hz).1
    have hzdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane)
        1 n (n+1) ((a+b*(U v/T v))*(a⁻¹*2⁻¹)) := by
      filter_upwards [hZ, ht0] with v hv ht
      rw [ez v ht]
      exact .inl ⟨rfl, hN', .inl hv⟩
    have hden : ∀ᶠ v in 𝓝 t, (((a ≠ 0 ∧ d ≠ 0) ∧ n ≠ 0) ∧
        (PowerExtension.complexWithHeads E).pow (T v) n ≠ 0) ∨
        (PowerExtension.complexWithHeads E).powDefined
          (2*a*d*n*(PowerExtension.complexWithHeads E).pow (T v) n) (-1) :=
      hP.mono fun v hv => .inl ⟨⟨⟨ha,hs0⟩,hn0⟩,hv⟩
    simp only [Complex.tan]
    repeat' first | assumption | apply And.intro
    exact .inl ha
  · have dV : HasDerivAt V d t := by simpa [V] using ((hasDerivAt_id' t).const_mul d).const_add c
    have dT : HasDerivAt T (-d*U t) t := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_cos _).comp t dV
    have dU : HasDerivAt U (-(-d)*T t) t := by
      simpa only [Function.comp_def, T, U, neg_mul, mul_neg, neg_neg, mul_comm] using (Complex.hasDerivAt_sin _).comp t dV
    have hsq : T t^2+U t^2=1 := by simp [T,U,add_comm, Complex.sin_sq_add_cos_sq]
    have hAe (v : ℂ) : a*T v+b*U v = A v := by simp [A,T,U,add_comm]
    have main := isotropic_trig_hypergeom_deriv E ha hb (s := -d) (by simpa using hs0)
      (hab) hN' hn0 dT dU hsq hT.self_of_nhds ((hAe t).symm ▸ hA.self_of_nhds)
      (show 1-(a*T t+b*U t)/(2*a*T t) ∈ Complex.slitPlane by rw [hAe]; exact hZ.self_of_nhds)
    refine (main.congr_of_eventuallyEq (ht0.mono fun v ht => ?_)).congr_deriv ?_
    · change -(b * A v^n * ((T v^n)⁻¹*(n⁻¹*(d⁻¹*(a⁻¹*2⁻¹)))) *
          hypergeometric2F1 1 n (n+1) ((a+b*(U v/T v))*(a⁻¹*2⁻¹))) = _
      dsimp only
      rw [ez v ht, hAe, Complex.cpow_neg]
      change _ = b/(2*a*(-d)*n)*(A v^n*(T v^n)⁻¹)*hypergeometric2F1 1 n (n+1) (Z v)
      simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, neg_mul, mul_neg]
      ring
    · dsimp only
      rw [hAe]
      rfl

end OSR.Rubi
