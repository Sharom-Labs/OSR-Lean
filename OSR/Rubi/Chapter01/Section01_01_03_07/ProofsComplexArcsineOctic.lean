module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRule035
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticOcticComplex
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiQuartic
import OSR.Toolkit.ErrorIntegrals

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

def complexOcticK : Expr := .fn "r" (.args [.var "b", .var "a"])
def complexOcticY : Expr := .app2 .mul complexOcticK (.var "x")
def complexOcticP (ε : Int) : Expr := .app2 .sub (.int 1) (.app2 .mul (.int ε) (.pow complexOcticY (.int 2)))
def complexOcticCut : Expr := .app2 .mul (.pow (complexOcticP 1) (.int 2)) (.pow (.pow (complexOcticP (-1)) (.int 2)) (.int (-1)))
def complexOcticAlpha : Expr := .app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.int 2) (.int (-1))))) (.pow (.int 2) (.int (-1)))
def complexOcticBeta : Expr := .app2 .mul (.app2 .sub (.int 1) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.int 2) (.int (-1))))) (.pow (.int 2) (.int (-1)))
def complexOcticQ : Expr := .app2 .mul (.int 2) (.app2 .root complexOcticAlpha (.int 2))
def complexOcticM : Expr := .app2 .mul complexOcticBeta (.pow complexOcticAlpha (.int (-1)))
def complexOcticW (ε : Int) (s : Expr) : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul complexOcticQ s) complexOcticY) (.pow (complexOcticP ε) (.int (-1)))
def complexOcticF : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))
def complexOcticPrimitiveTerm (ε : Int) (s : Expr) : Expr :=
  let w := complexOcticW ε s
  let U := Expr.app2 .sub (.int 1) (.pow w (.int 2))
  let V := Expr.app2 .sub (.int 1) (.app2 .mul complexOcticM (.pow w (.int 2)))
  let f := Expr.app2 .root complexOcticF (.int 2)
  let C := Expr.app2 .mul (.app2 .mul complexOcticQ s) complexOcticK
  let G := Expr.app2 .mul
    (.app2 .mul (.app2 .mul (.pow (complexOcticP ε) (.int 2)) (.app2 .root U (.int 2))) (.app2 .root V (.int 2)))
    (.pow (.app2 .mul f C) (.int (-1)))
  .app2 .mul G (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin w, complexOcticM]))

def complexOcticConditions : List Condition := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0),
  .eq (.app2 .mul (.var "a") (.pow complexOcticK (.int 8))) (.var "b")]

/-- Two arcsines with a shared normalized quotient cut, for arbitrary quadratic weights. -/
def rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines : CalculusRule :=
  let e := Expr.app2 .mul (.var "d") (.pow (.pow complexOcticK (.int 2)) (.int (-1)))
  { rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines"
    conditions := complexOcticConditions
    offCutComplex := [complexOcticCut]
    result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add
      (.app2 .mul (.app2 .add (.var "c") e) (complexOcticPrimitiveTerm 1 (.head ⟨"nums1", "i"⟩ .nil)))
      (.app2 .mul (.app2 .sub (.var "c") e) (complexOcticPrimitiveTerm (-1) (.int 1)))) }

def rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines.heads : List HeadSemantics := [ellipticF, imaginaryUnit]

private theorem complex_octic_conditions (E : HeadInterpretation ℂ) {env : String → ℂ}
    (hc : ∀ c ∈ complexOcticConditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) :
    let k := E.fn "r" [env "b", env "a"]
    env "a" ≠ 0 ∧ env "b" ≠ 0 ∧ E.fnDefined "r" [env "b", env "a"] ∧ env "a" * k ^ 8 = env "b" := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have p8 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 8 = z ^ 8 := by simpa using K.pow_int z 8
  simp [complexOcticConditions, complexOcticK, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    p8] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

private theorem complex_octic_cut_thin (E : HeadInterpretation ℂ) (body : Expr) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" complexOcticConditions body [complexOcticCut] := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t => ?_
  obtain ⟨_, hb, hd, hkb⟩ := complex_octic_conditions E hc
  let k := E.fn "r" [env "b", env "a"]
  have hk : k ≠ 0 := fun h => hb (by rw [← hkb, show E.fn "r" [env "b", env "a"] = 0 from h]; simp)
  let P := fun x : ℂ => 1 + (k * x) ^ 2
  let M := fun x : ℂ => 1 - (k * x) ^ 2
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [octic_cut_has_nonzero_derivative_near hk t] with z hz cut hcut
  have hzP : P z ≠ 0 := hz.1
  have hz0 := (show Continuous P by dsimp [P]; fun_prop).continuousAt.eventually_ne hzP
  simp only [List.mem_singleton] at hcut
  subst cut
  refine ⟨hz0.mono (fun x hx => ?_), Or.inl (hz.2.congr fun x => ?_)⟩
  · norm_num [complexOcticCut, complexOcticP, complexOcticY, complexOcticK, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
      intValue?_neg_one_complex, hd, P, k] at hx ⊢
    exact Or.inl hx
  · simp [complexOcticCut, complexOcticP, complexOcticY, complexOcticK, evalWithPowers,
      evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, k, P, M, div_eq_mul_inv]

theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines.heads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    (by simp [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines.heads, AllHeadsHaveMeaning, ellipticF, imaginaryUnit])
    (fun E _ => complex_octic_cut_thin E _) fun E hE env hc t hF hC => ?_
  obtain ⟨ha, hb, hd, hkb⟩ := complex_octic_conditions E hc
  obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines.heads]) hE
  have H := EllipticFHeadHasItsMeaning.complex (fun h hm m hv => hE h (by simp_all [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines.heads]) m hv)
  have hv (u v : ℂ) : E.head ⟨"rubi1", "EllipticF"⟩ [u,v] = complexEllipticF u v := H.val u v
  have dom (u v : ℂ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [u,v] ↔ ComplexEllipticFDomain u v := H.dom u v
  have K := PowerDerivativeLaws.complexWithHeads E
  have p8 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 8 = z ^ 8 := by simpa using K.pow_int z 8
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c, hd' : env "d" = d at *
  let k := E.fn "r" [b, a]
  change a * k ^ 8 = b at hkb
  have hk : k ≠ 0 := fun h => hb (by rw [← hkb, h]; simp)
  have hA (x : ℂ) : a + b * x ^ 8 = a * (1 + (k * x) ^ 8) := by rw [← hkb, mul_pow]; ring
  have h8 : intValue? (8 : ℂ) = some 8 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  simp [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, complexOcticCut, complexOcticP, complexOcticY, complexOcticK,
    evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, ha', hb'] at hC
  have hcZ : ∀ᶠ x in 𝓝 t, (1 - (k * x) ^ 2) ^ 2 / (1 + (k * x) ^ 2) ^ 2 ∈ Complex.slitPlane := hC
  simp [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, DefinedWithPowers, evalWithPowers, K.pow_neg_one, p8, ha', hb',
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h8, intValue?_two_complex,
    intValue?_neg_one_complex] at hF
  have hf : ∀ᶠ x in 𝓝 t, a + b * x ^ 8 ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x h1 h2
    exact h1.resolve_right fun hz => K.ne_zero_of_ne_zero_or_powDefined_neg_one h2 (by simp [hz, ComplexFunctions.sqrt])
  have two_slit : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have haE : (1 + ComplexFunctions.sqrt (2 : ℂ) * 2⁻¹) * 2⁻¹ = (octicAlpha : ℂ) := by
    rw [complex_sqrt_two_eq_ofReal_sqrt_two]; unfold octicAlpha; push_cast; ring
  have hbE : (1 - ComplexFunctions.sqrt (2 : ℂ) * 2⁻¹) * 2⁻¹ = (octicBeta : ℂ) := by
    rw [complex_sqrt_two_eq_ofReal_sqrt_two]; unfold octicBeta; push_cast; ring
  constructor
  · filter_upwards [hcZ, hf] with x hx hf'
    obtain ⟨hp, hUp, hVp⟩ := octic_complex_signed_cuts hx 1 Complex.I (Or.inl rfl) Complex.I_sq
    obtain ⟨hm, hUm, hVm⟩ := octic_complex_signed_cuts hx (-1) 1 (Or.inr rfl) (by norm_num)
    have Hdom := (hasDerivAt_elliptic_octic_weighted_complex (c := c) (d := d) ha hk hx ((hA x) ▸ hf')).1
    have hDp := Hdom 1 Complex.I (Or.inl rfl) Complex.I_sq
    have hDm := Hdom (-1) 1 (Or.inr rfl) (by norm_num)
    have hα_pos := octic_parameters.1.trans octic_parameters.2.1
    have hα_cut : (octicAlpha : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hα_pos
    have hα0 : (octicAlpha : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hα_cut
    have hq := mul_ne_zero two_ne_zero (sqrt_ne_zero_of_mem_slitPlane hα_cut)
    have hfp := sqrt_ne_zero_of_mem_slitPlane hf'
    simp only [div_eq_mul_inv, one_mul, mul_one, neg_one_mul, sub_neg_eq_add] at hp hm hUp hUm hVp hVm hDp hDm
    simp only [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, complexOcticPrimitiveTerm, complexOcticW, complexOcticP,
      complexOcticY, complexOcticK, complexOcticAlpha, complexOcticBeta, complexOcticQ, complexOcticM, complexOcticF,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one,
      K.pow_two, p8, h8, ha', hb', FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, intValue?_neg_one_complex, Expr.closed, Option.some.injEq, exists_eq_left',
      Int.reduceLT, true_implies, false_implies, and_true, true_and, true_or, Bool.true_eq, hi, hiD, hd, haE, hbE,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, mul_one, neg_one_mul, sub_neg_eq_add, dom, two_slit,
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x")]
    repeat' apply And.intro
    all_goals first
      | exact hUp
      | exact hUm
      | exact hDp.1
      | exact hDm.1
      | exact hDp.2
      | exact hDm.2
      | (apply Or.inl
         first
         | exact hp
         | exact hm
         | exact hUp
         | exact hUm
         | exact hVp
         | exact hVm
         | exact hα_cut
         | exact hf'
         | exact hα0
         | exact two_ne_zero
         | exact pow_ne_zero _ hk
         | exact mul_ne_zero hfp (mul_ne_zero (mul_ne_zero hq Complex.I_ne_zero) hk)
         | exact mul_ne_zero hfp (mul_ne_zero hq hk))
  · have deriv := (hasDerivAt_elliptic_octic_weighted_complex (c := c) (d := d) ha hk hcZ.self_of_nhds ((hA t) ▸ hf.self_of_nhds)).2
    simp only [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, complexOcticPrimitiveTerm, complexOcticW, complexOcticP,
      complexOcticY, complexOcticK, complexOcticAlpha, complexOcticBeta, complexOcticQ, complexOcticM, complexOcticF,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, p8, ha', hb', hc', hd',
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, hi, hv, haE, hbE, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
    simpa only [← hA, div_eq_mul_inv] using deriv

def octicArcsineSampleHead : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- At `a = b = r = 1`, the complex variant also applies at `x = 0`, with cut quotient `1`. -/
theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines_applies_complex :
    ∃ env, RuleAppliesAt (FieldInterpretation.complex.withHeadInterpretation octicArcsineSampleHead)
      rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines env 0 ∧
      eval (FieldInterpretation.complex.withHeadInterpretation octicArcsineSampleHead)
        (Function.update env "x" 0) complexOcticCut ∈ Complex.slitPlane := by
  refine ⟨fun _ => 1, ⟨?_, ?_⟩, ?_⟩
  · have h8 : intValue? (8 : ℂ) = some 8 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, complexOcticConditions, complexOcticK, Condition.Holds, Defined,
      DefinedArguments, eval, evalArguments, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, octicArcsineSampleHead, h8]
  · have h8 : intValue? (8 : ℂ) = some 8 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ^ 8 ∈ Complex.slitPlane :=
      (show Continuous (fun x : ℂ => 1 + x ^ 8) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h] with x hx
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormComplexArcsines, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, h8, intValue?_two_complex, intValue?_neg_one_complex,
      hx, sqrt_ne_zero_of_mem_slitPlane hx]
  · norm_num [complexOcticCut, complexOcticP, complexOcticY, complexOcticK, eval, evalArguments,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, octicArcsineSampleHead,
      intValue?_neg_one_complex, intValue?_two_complex]

end OSR.Rubi
