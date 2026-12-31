module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
public import OSR.RubiExtension.Toolkit.ThreeRadicalOrderedPole
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The quartic moment on the ordered real exterior chart -/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads

/-- Algebraic boundary for the fourth moment; the denominator can be
any one of the three factors. No ordering or intercept sign is needed. -/
theorem real_three_radical_divisor_boundary {a b c d e f x : ℝ}
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let U (t : ℝ) := a+b*t^2
    let V (t : ℝ) := c+d*t^2
    let W (t : ℝ) := e+f*t^2
    let Y (t : ℝ) := Real.sqrt (U t)*Real.sqrt (V t)*Real.sqrt (W t)
    HasDerivAt (fun t => t*Y t/U t)
      ((x^2*(d*W x+f*V x)+a*V x*W x/U x)/Y x) x := by
  intro U V W Y
  have line (A B : ℝ) : HasDerivAt (fun t : ℝ => A+B*t^2) (2*B*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul B).const_add A using 1
    · rfl
    · simp [id_eq]; ring
  have rU := (Real.sqrt_pos.mpr hU).ne'
  have rV := (Real.sqrt_pos.mpr hV).ne'
  have rW := (Real.sqrt_pos.mpr hW).ne'
  have sU := (Real.hasDerivAt_sqrt hU.ne').comp x (line a b)
  have sV := (Real.hasDerivAt_sqrt hV.ne').comp x (line c d)
  have sW := (Real.hasDerivAt_sqrt hW.ne').comp x (line e f)
  have dY := (sU.fun_mul sV).fun_mul sW
  have H := ((hasDerivAt_id x).fun_mul dY).fun_div (line a b) hU.ne'
  refine H.congr_deriv ?_
  dsimp only [Function.comp_apply,id_eq]
  have eU : Real.sqrt (U x)^2 = U x := Real.sq_sqrt hU.le
  have eV : Real.sqrt (V x)^2 = V x := Real.sq_sqrt hV.le
  have eW : Real.sqrt (W x)^2 = W x := Real.sq_sqrt hW.le
  let y' := (1/(2*Real.sqrt (U x))*(2*b*x)*Real.sqrt (V x) +
    Real.sqrt (U x)*(1/(2*Real.sqrt (V x))*(2*d*x)))*Real.sqrt (W x) +
    Real.sqrt (U x)*Real.sqrt (V x)*(1/(2*Real.sqrt (W x))*(2*f*x))
  change ((1*Y x+x*y')*U x-x*Y x*(2*b*x))/(U x)^2 = _
  dsimp only [Y,y']
  generalize Real.sqrt (U x) = A at rU eU ⊢
  generalize Real.sqrt (V x) = B at rV eV ⊢
  generalize Real.sqrt (W x) = C at rW eW ⊢
  field_simp [rU,rV,rW,show U x ≠ 0 from hU.ne']
  rw [eU,eV,eW]
  dsimp [U,V,W]
  ring

/-- Keep the branch-pole residual at the denominator radical of the chart.
Its weight is `x²/U`, so the ordered second-kind terminal applies without
requiring a further change of branch coordinate. -/
theorem real_three_radical_ordered_fourth {a b c d e f x : ℝ}
    (he : e < 0) (hb : b ≠ 0) (hd : d ≠ 0) (hD : 0 < a*f-b*e) (hT : 0 < b*c-a*d)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let D := a*f-b*e
    let T := b*c-a*d
    let G := c*f-d*e
    let L := T/G
    let k := a/(e*L)
    let n := b/(f*L)
    let U (t : ℝ) := a+b*t^2
    let V (t : ℝ) := c+d*t^2
    let W (t : ℝ) := e+f*t^2
    let Y (t : ℝ) := Real.sqrt (U t)*Real.sqrt (V t)*Real.sqrt (W t)
    let w (t : ℝ) := Real.sqrt L*Real.sqrt (W t)/Real.sqrt (U t)
    let S := Real.sqrt ((-e)*T)
    0 < G ∧ 0 < L ∧ 0 < f ∧ x ≠ 0 ∧ -1 < w x ∧ w x < 1 ∧
      RealEllipticPiDomain n (Real.arcsin (w x)) k ∧
      HasDerivAt (fun t =>
        (b*(t*Y t/U t) - (b*c*e)*((t/Real.sqrt (t^2))*realEllipticF (Real.arcsin (w t)) k/S) -
          (b*(c*f+d*e)+a*d*f)*((t/Real.sqrt (t^2))*
            ((D/f)*realEllipticPi n (Real.arcsin (w t)) k-a*realEllipticF (Real.arcsin (w t)) k)/(b*S)) -
          (D*T)*((t/Real.sqrt (t^2))*realEllipticE (Real.arcsin (w t)) k/((D/(-e))*S)))/(2*b*d*f))
        (x^4/Y x) x := by
  intro D T G L k n U V W Y w S
  obtain ⟨hG,hL,hf,hx,hlo,hhi,hdom,hF,hE,hPi⟩ := real_three_radical_ordered_chart he hD hT hU hV hW
  have H' := real_three_radical_divisor_boundary hU hV hW
  have nY : Y x ≠ 0 := mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hU).ne'
    (Real.sqrt_pos.mpr hV).ne') (Real.sqrt_pos.mpr hW).ne'
  refine ⟨hG,hL,hf,hx,hlo,hhi,hdom,?_⟩
  refine (((((H'.const_mul b).fun_sub (hF.const_mul (b*c*e))).fun_sub
    ((hPi hb).const_mul (b*(c*f+d*e)+a*d*f))).fun_sub
    (hE.const_mul (D*T))).div_const (2*b*d*f)).congr_deriv ?_
  change (b*((x^2*(d*W x+f*V x)+a*V x*W x/U x)/Y x) - (b*c*e)*(Y x)⁻¹ -
    (b*(c*f+d*e)+a*d*f)*(x^2/Y x) - D*T*(x^2/U x/Y x))/(2*b*d*f) = x^4/Y x
  field_simp [nY,hb,hd,hf.ne',show U x ≠ 0 from hU.ne']
  dsimp [U,V,W,D,T]
  ring

end OSR.RubiExtension.Toolkit
