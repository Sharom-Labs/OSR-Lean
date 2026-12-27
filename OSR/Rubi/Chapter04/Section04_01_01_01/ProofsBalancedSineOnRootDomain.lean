module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules012To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.PositiveFactor

@[expose] public section
noncomputable section

/-! # The balanced sine hypergeometric primitive on its root domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The only additional restriction on a complex point is the cut of the square root. -/
def rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain : CalculusRule :=
  { rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm with
    id := "integration.rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:18"
    offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .gt (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.heads : List HeadSemantics :=
  [OSR.Heads.hypergeometric2F1]

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

private theorem comp_symm_of_off_cut [CharZero 𝕜] (H : Hypergeometric2F1DerivativeLaws I P F Off)
    {a b c p t z' : 𝕜} {z : 𝕜 → 𝕜} (hb : ¬IsNonpositiveInteger b)
    (hc : c = b + 1) (hp : p = -a) (ho : Off (z t)) (hz : HasDerivAt z z' t) :
    Hypergeometric2F1Domain Off b a c (z t) ∧
      ∃ F', HasDerivAt (fun v => F b a c (z v)) (F' * z') t ∧
        z t * F' + b * F b a c (z t) = b * P.pow (1 - z t) p := by
  subst hc hp
  obtain ⟨F', h1, h2⟩ := H.deriv a b (z t) hb (Or.inl ho)
  have e : ∀ w, F b a (b + 1) w = F a b (b + 1) w := fun w => H.symm _ _ _ _ (Or.inr rfl)
  simp only [e]
  have hd : Hypergeometric2F1Domain Off a b (b+1) (z t) := .inl ⟨rfl, hb, .inl ho⟩
  exact ⟨hd.symm, F', h1.comp t hz, h2⟩
private theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (R : EllipticRadicandLaws I P) (two : I.lt 0 2)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (sin : ∀ u, HasDerivAt I.sin (I.cos u) u) (cos : ∀ u, HasDerivAt I.cos (-I.sin u) u)
    (sc : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1)
    {B : Expr}
    (hEval : ∀ env (v : 𝕜), evalWithPowers I P (Function.update env "x" v) B =
      P.pow (env "a" + env "b" * I.sin (env "c" + env "d" * v)) (env "n"))
    (hsource : ∀ env (t : 𝕜), I.lt 0 (env "a") → env "a"^2 = env "b"^2 →
      DefinedWithPowers I P (Function.update env "x" t) B →
      let s := I.sin (env "c" + env "d" * t)
      let w := env "a" + env "b" * s
      P.powDefined w (env "n") ∧ I.rootDefined w 2 ∧ Off (2⁻¹ * (1 + -(env "b" * s * (env "a")⁻¹)))) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.conditions B rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.result := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain, rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs ⊢
  obtain ⟨hab, ha, hd⟩ := hcs
  have hbal : env "a"^2 = env "b"^2 := by linear_combination hab
  have hDomain := hF.mono fun v hv => hsource env v ha hbal hv
  have hVal (v) : evalWithPowers I P (Function.update env "x" v) B =
      P.pow (env "a" + env "b" * I.sin (env "c" + env "d" * v)) (env "n") := by
    exact hEval env v
  rw [hVal t]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have ha0 := (H.inv_pos a ha).2
  have h20 := (H.inv_pos 2 two).2
  -- the powers of `w = a + b sin u`
  have pw : ∀ w, P.powDefined w n → I.rootDefined w 2 → w ≠ 0 ∧ I.rootDefined w 2 ∧ P.powDefined (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) ∧
      P.powDefined a (n + -2⁻¹) ∧ P.powDefined 2 (n + -2⁻¹) ∧
      P.pow w n = P.pow 2 (n + -2⁻¹) * P.pow a (n + -2⁻¹) * P.pow (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) *
        I.root w 2 := fun w hw wr => by
    have w0 := K.ne_zero _ _ hw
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
  have key : ∀ v, Off (2⁻¹ * (1 + -(b * I.sin (c + d * v) * a⁻¹))) → _ := fun v hv =>
    comp_symm_of_off_cut H (a := 2⁻¹ + -n) (b := 2⁻¹) (c := 3 * 2⁻¹) (p := n + -2⁻¹) (t := v)
      (z := fun v => 2⁻¹ * (1 + -(b * I.sin (c + d * v) * a⁻¹)))
      (z' := 2⁻¹ * -(b * (I.cos (c + d * v) * d) * a⁻¹))
      (Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by field_simp)) (by field_simp; norm_num) (by ring) hv
      ((((hsv v).const_mul b).mul_const a⁻¹).fun_neg.const_add 1 |>.const_mul 2⁻¹)
  obtain ⟨p0, root0, off0⟩ := hDomain.self_of_nhds
  obtain ⟨w0, wr, d1, d2, d3, e3⟩ := pw _ p0 root0
  obtain ⟨h1, F', h2, h3⟩ := key t off0
  rw [e2] at h3
  have r0 := R.root_ne_zero wr w0
  have r2 := R.sq _ wr
  have hr := (rd _ wr w0).comp t (((hsv t).const_mul b).const_add a)
  have hc : HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    (cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  have hsc := sc (c + d * t)
  have e4 : n + 2⁻¹ = (n + -2⁻¹) + 1 := by field_simp; ring
  refine ⟨⟨⟨⟨e4 ▸ K.defined_add_one d3, d2⟩, hDomain.mono fun v hv => hv.2.1,
    hDomain.mono fun v hv => Or.inl ⟨hd, R.root_ne_zero hv.2.1 (K.ne_zero _ _ hv.1)⟩⟩, Or.inl ha0,
    hDomain.mono fun v hv => (key v hv.2.2).1⟩,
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


end


theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.heads
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  refine rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain_holds_of_laws K
    (PowerAlgebraLaws.real_with_heads E) (Hypergeometric2F1DerivativeLaws.real
      (by simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.heads]) hE)
    (EllipticRadicandLaws.real E) two_pos (InverseFunctionDerivativeLaws.real.root)
    Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq ?_ ?_
  · intros; simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, evalWithPowers]
  · intro env t ha hab hF
    simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, DefinedWithPowers, evalWithPowers] at hF
    change 0 < env "a" at ha
    let u := env "c" + env "d" * t
    let s := Real.sin u
    have he : env "b" = env "a" ∨ env "b" = -(env "a") := sq_eq_sq_iff_eq_or_eq_neg.mp hab.symm
    have hn : 0 ≤ env "a" + env "b" * s := by
      rcases he with h | h <;> rw [h]
      · nlinarith [Real.neg_one_le_sin u]
      · nlinarith [Real.sin_le_one u]
    have hp : 0 < env "a" + env "b" * s := hn.lt_of_ne (K.ne_zero _ _ hF).symm
    refine ⟨hF, ⟨intValue?_two_real, hp.le⟩, ?_⟩
    change 2⁻¹ * (1 + -(env "b" * s * (env "a")⁻¹)) < 1
    rw [show (2 : ℝ)⁻¹ * (1 + -(env "b" * s * (env "a")⁻¹)) = (env "a" - env "b"*s)/(2*env "a") by field_simp; ring]
    apply (div_lt_one (by positivity : 0 < 2 * env "a")).2
    linarith

private theorem sine_binomial_cuts_thin (E : HeadInterpretation ℂ) :
    let r := rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" r.conditions r.body r.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  simp only [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain, List.mem_singleton] at he
  subst e
  have hcs1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hcs2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hcs3 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  let K := PowerDerivativeLaws.complexWithHeads E
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs1 hcs2 hcs3
  have ha := (exists_real_of_pos hcs2)
  have hb : env "b" ≠ 0 := by
    intro hb
    obtain ⟨r, hr, h⟩ := ha
    rw [h, hb] at hcs1
    have := congrArg Complex.re hcs1
    exact (ne_of_gt (sq_pos_of_pos hr)) (by simpa [← Complex.ofReal_pow] using this)
  refine ⟨.of_forall fun _ => by simp [DefinedWithPowers], ?_⟩
  simpa [evalWithPowers, Function.update_of_ne] using
    (((hasNonzeroDerivativeNear_sine (E := E) (a := env "c") (t := t) hcs3).const_mul hb).const_add (env "a"))

theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.heads
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain .complex := .of_off_all_cuts (by decide) <| by
  let r := rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨sine_binomial_cuts_thin E, ?_⟩⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  refine rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain_holds_of_laws K
    (PowerAlgebraLaws.complex_with_heads E) (Hypergeometric2F1DerivativeLaws.complex
      (by simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.heads]) hE)
    (EllipticRadicandLaws.complex E) ⟨rfl, rfl, by simp⟩ (InverseFunctionDerivativeLaws.complex.root)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq
    (B := undefinedOnBranchCutsOf r.body r.offCutComplex) ?_ ?_
  · intros; simp [evalWithPowers_undefinedOnBranchCutsOf, r,
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, evalWithPowers]
  · intro env t ha _ hF
    obtain ⟨hbody, hslit⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) r.body r.offCutComplex).1 hF
    let w : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))
    have hw := (hslit w (by simp [r, w, rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain])).2
    simp [w, evalWithPowers] at hw
    simp [r, rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
      rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, DefinedWithPowers, evalWithPowers] at hbody
    refine ⟨hbody, ⟨intValue?_two_complex, .inl hw⟩, ?_⟩
    let s := Complex.sin (env "c" + env "d" * t)
    change 1 - 2⁻¹*(1 + -(env "b" * s * (env "a")⁻¹)) ∈ Complex.slitPlane
    obtain ⟨a, ha', hcast⟩ := exists_real_of_pos ha
    change env "a" + env "b" * s ∈ Complex.slitPlane at hw
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha'.ne'
    rw [show 1 - 2⁻¹ * (1 + -(env "b" * s * (env "a")⁻¹)) =
        ((2⁻¹ * a⁻¹ : ℝ) : ℂ) * (env "a" + env "b" * s) by
          rw [hcast]; push_cast; field_simp [ha0]; ring]
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    have h0 : 0 < (2⁻¹ * a⁻¹ : ℝ) := by positivity
    simpa [h0, h0.ne', s] using hw

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "x" ∨ k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.conditions ∧
    TermIsDefined .real .real env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.body := by
  norm_num [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
    rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real]

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "x" ∨ k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain.body := by
  norm_num [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormOnRootDomain,
    rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
