module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules003To006

@[expose] public section
noncomputable section

/-! # Real sine and cosine integrals for aligned sine-over-affine inputs -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

namespace RealSineOverAffine

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def d := Expr.var "d"
def e := Expr.var "e"
def w := mul (.var "f") (.var "fz")
def u := add (.var "c") (mul d (.var "x"))
def t := mul (div w d) u
def arg := add e (mul w (.var "x"))
def phase (cosine : Bool) : Expr := if cosine then div (.const .pi) (.int 2) else .int 0

def chart (r : CalculusRule) (cosine : Bool) : CalculusRule :=
  { r with
    shape := .antideriv
    x := "x"
    body := div (.app1 .sin arg) u
    result := div (if cosine then .head ⟨"rubi1", "CosIntegral"⟩ (.args [.app1 .abs t])
      else .head ⟨"rubi1", "SinIntegral"⟩ (.args [t])) d
    description := "Real sine or absolute-argument cosine integral of the aligned affine phase"
    conditions := [.eq (mul d (sub e (phase cosine))) (mul (.var "c") w),
      .ne d (.int 0), .ne w (.int 0)] }

def headList (cosine : Bool) : List HeadSemantics := if cosine then [cosIntegral] else [sinIntegral]

open Lean.Parser.Tactic in
macro "read_sine_over_affine" loc:(location)? : tactic =>
  `(tactic| simp [chart, arg, phase, t, u, w, RealSineOverAffine.add, RealSineOverAffine.mul,
    RealSineOverAffine.sub, RealSineOverAffine.div, RealSineOverAffine.e, RealSineOverAffine.d,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] $[$loc]?)


private theorem cos_integral_comp_abs {T : ℝ → ℝ} {x k : ℝ} (ht : T x ≠ 0) (hd : HasDerivAt T k x) :
    HasDerivAt (fun v => realCosIntegral |T v|) (Real.cos (T x) / T x * k) x := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · have H : ∀ᶠ v in 𝓝 x, T v < 0 := hd.continuousAt.eventually_lt continuousAt_const hn
    have h := (hasDerivAt_realCosIntegral (neg_pos.mpr hn)).comp x hd.neg
    have hh := h.congr_of_eventuallyEq (f₁ := fun v => realCosIntegral |T v|) (H.mono fun v hv => by simp [abs_of_neg hv])
    simpa [Real.cos_neg, div_neg] using hh
  · have H : ∀ᶠ v in 𝓝 x, 0 < T v := continuousAt_const.eventually_lt hd.continuousAt hp
    exact ((hasDerivAt_realCosIntegral hp).comp x hd).congr_of_eventuallyEq
      (H.mono fun v hv => by simp [abs_of_pos hv])

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cosine : Bool)
    (hE : E.Admits HeadSemantics.real (headList cosine)) :
    (chart r cosine).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cosine).body := by
  cases cosine <;> (intro env hc x hF; read_sine_over_affine at hc hF ⊢)
  all_goals
    obtain ⟨align, hd, hf, hfz⟩ := hc
    have hw := mul_ne_zero hf hfz
    generalize env "c" = c, env "d" = d, env "e" = e, env "f" * env "fz" = w at *
    let T v := w / d * (c+d*v)
    have dT : HasDerivAt T w x :=
      ((((hasDerivAt_id' x).const_mul d).const_add c).const_mul (w/d)).congr_deriv (by field_simp)
    have ht : ∀ᶠ v in 𝓝 x, T v ≠ 0 := hF.mono fun _ hv => mul_ne_zero (div_ne_zero hw hd) hv
    have hh (v : ℝ) : w / d * (c+d*v) = w*c/d + w*v := by field_simp
  case false =>
    have meaning := hE sinIntegral (by simp [headList]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, sinIntegral] at meaning
    have E0 (v : ℝ) := (meaning [T v]).1
    refine ⟨⟨⟨hd, .of_forall fun v => (meaning [T v]).2.2 trivial⟩, hd⟩, ?_⟩
    simp only [show ∀ v, w / d * (c + d*v) = T v from fun _ => rfl, E0]
    have h := ((hasDerivAt_realSinIntegral (T x)).comp x dT).div_const d
    refine h.congr_deriv ?_
    rw [dslope_of_ne _ ht.self_of_nhds]
    simp only [slope_def_field, Real.sin_zero, sub_zero]
    have es : e + w*x = T x := by dsimp [T]; rw [hh]; congr 1; apply (eq_div_iff hd).2; linear_combination align
    rw [es]
    dsimp [T]
    field_simp [hF.self_of_nhds]
  case true =>
    have meaning := hE cosIntegral (by simp [headList]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, cosIntegral] at meaning
    have E0 (v : ℝ) := (meaning [|T v|]).1
    simp only [← abs_mul]
    refine ⟨⟨⟨hd, ht.mono fun v hv => (meaning [|T v|]).2.2 (abs_pos.mpr hv)⟩, hd⟩, ?_⟩
    simp only [show ∀ v, w / d * (c + d*v) = T v from fun _ => rfl, E0]
    refine ((cos_integral_comp_abs ht.self_of_nhds dT).div_const d).congr_deriv ?_
    have es : e + w*x = T x + Real.pi / 2 := by
      dsimp [T]
      rw [hh]
      have h : e - Real.pi / 2 = w*c/d := (eq_div_iff hd).2 (by linear_combination align)
      linarith
    rw [es, Real.sin_add_pi_div_two]
    dsimp [T]
    field_simp [hF.self_of_nhds]

end RealSineOverAffine

/-- Express the aligned real phase using a real trigonometric integral. -/
def rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral : CalculusRule :=
  { RealSineOverAffine.chart rubi04_01_10Rule003SinOverLinearClosedForm false with id := "integration.rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral" }

noncomputable def rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral.heads : List HeadSemantics := RealSineOverAffine.headList false

theorem rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral_holds_real :
    rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral.HoldsForAllExponentsWithHeads rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral.heads .real :=
  ⟨by simp [rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral.heads, RealSineOverAffine.headList, AllHeadsHaveMeaning, sinIntegral],
    fun E hE => RealSineOverAffine.holds E rubi04_01_10Rule003SinOverLinearClosedForm false hE⟩

/-- At `c=-1, d=f=fz=1` the indicated aligned phase has nonzero derivative of the integrand. -/
private theorem sine_over_affine_instance_3 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral
    let env : String → ℝ := fun v => if v = "x" then 1 + Real.pi / 2
      else if v = "e" then -1 else if v = "c" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_10Rule003SinOverLinearClosedFormRealIntegral]
  read_sine_over_affine

/-- Express the aligned real phase using a real trigonometric integral. -/
def rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral : CalculusRule :=
  { RealSineOverAffine.chart rubi04_01_10Rule005SinOverLinearClosedForm true with id := "integration.rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral" }

noncomputable def rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral.heads : List HeadSemantics := RealSineOverAffine.headList true

theorem rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral_holds_real :
    rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral.HoldsForAllExponentsWithHeads rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral.heads .real :=
  ⟨by simp [rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral.heads, RealSineOverAffine.headList, AllHeadsHaveMeaning, cosIntegral],
    fun E hE => RealSineOverAffine.holds E rubi04_01_10Rule005SinOverLinearClosedForm true hE⟩

/-- At `c=-1, d=f=fz=1` the indicated aligned phase has nonzero derivative of the integrand. -/
private theorem sine_over_affine_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral
    let env : String → ℝ := fun v => if v = "x" then 1 + Real.pi
      else if v = "e" then -1 + Real.pi / 2 else if v = "c" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_10Rule005SinOverLinearClosedFormRealIntegral]
  read_sine_over_affine

/-- Express the aligned real phase using a real trigonometric integral. -/
def rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral : CalculusRule :=
  { RealSineOverAffine.chart rubi04_01_10Rule006SinOverLinearClosedForm true with id := "integration.rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral" }

noncomputable def rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral.heads : List HeadSemantics := RealSineOverAffine.headList true

theorem rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral_holds_real :
    rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral.HoldsForAllExponentsWithHeads rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral.heads .real :=
  ⟨by simp [rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral.heads, RealSineOverAffine.headList, AllHeadsHaveMeaning, cosIntegral],
    fun E hE => RealSineOverAffine.holds E rubi04_01_10Rule006SinOverLinearClosedForm true hE⟩

/-- At `c=-1, d=f=fz=1` the indicated aligned phase has nonzero derivative of the integrand. -/
private theorem sine_over_affine_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral
    let env : String → ℝ := fun v => if v = "x" then 1 + Real.pi
      else if v = "e" then -1 + Real.pi / 2 else if v = "c" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_10Rule006SinOverLinearClosedFormRealIntegral]
  read_sine_over_affine

end OSR.Rubi
