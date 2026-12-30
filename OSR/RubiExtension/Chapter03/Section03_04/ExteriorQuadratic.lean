module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-! # The real even quadratic base on the outside intervals -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

/-- Q4 with negative constant term and positive radicand. The sign of the
constant square root `v` selects the left or the right interval. -/
theorem rubiExtension03_04ExteriorArcsinhBase_holds_real
    (a b c d r v p x : ℝ) (hr : 0 < r) (hvx : 0 < v*x)
    (hQ : 0 < quadratic (-(r^2)) (v^2) x)
    (hD : PowerExtension.real.powDefined (d * quadratic (-(r^2)) (v^2) x) p)
    (hW : 0 < logArgument PowerExtension.real c d (-(r^2)) (v^2) p x) :
  let S := fun t => Real.sqrt (quadratic (-(r^2)) (v^2) t)
  let A := fun t => Real.arsinh (S t/r)
  let Z := fun t => Real.exp (-2*A t)
  let L := logFactor PowerExtension.real Real.log a b c d (-(r^2)) (v^2) p
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Real.log (1-Z t))-(b*p)*(A t)^2+
    b*p*Heads.realPolyLog 2 (Z t))/v) (L x/S x) x := by
  dsimp only
  let Q := quadratic (-(r^2)) (v^2)
  let S := fun t => Real.sqrt (Q t)
  let A := fun t => Real.arsinh (S t/r)
  let Z := fun t => Real.exp (-2*A t)
  let L := logFactor PowerExtension.real Real.log a b c d (-(r^2)) (v^2) p
  have hv := left_ne_zero_of_mul hvx.ne'
  have hs : 0 < S x := Real.sqrt_pos.2 hQ
  have hss : (S x)^2 = -(r^2)+v^2*x^2 := Real.sq_sqrt hQ.le
  have hdq : HasDerivAt Q (2*v^2*x) x := by
    unfold Q quadratic
    convert (((hasDerivAt_id' x).pow 2).const_mul (v^2)).const_add (-(r^2)) using 1
    ring
  have hdS : HasDerivAt S (v^2*x/S x) x := by
    apply ((Real.hasDerivAt_sqrt hQ.ne').comp x hdq).congr_deriv
    change (1/(2*S x))*(2*v^2*x) = _
    ring
  have ha : Real.sqrt (1+(S x/r)^2) = v*x/r := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hvx.le hr.le)]
    rw [div_pow, div_pow, hss]; field_simp; ring
  have hA : HasDerivAt A (v*(S x)⁻¹) x := by
    apply ((Real.hasDerivAt_arsinh (S x/r)).comp x (hdS.div_const r)).congr_deriv
    rw [ha]; field_simp [right_ne_zero_of_mul hvx.ne']
  have hz : 0 < Z x := Real.exp_pos _
  have hz1 : Z x < 1 := by
    have hh : 0 < A x := by
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono (div_pos hs hr)
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hZ : HasDerivAt Z (-2*(v*(S x)⁻¹)*Z x) x := by
    apply ((Real.hasDerivAt_exp (-2*A x)).comp x (hA.const_mul (-2))).congr_deriv
    dsimp [Z]; ring
  have h1 : 0 < 1-Z x := sub_pos.2 hz1
  have hJ := (Real.hasDerivAt_log h1.ne').comp x (hZ.neg.const_add 1)
  have hLi := (Heads.hasDerivAt_realPolyLog 2 hz1 hz.ne').comp x hZ
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hz1] at hLi
  have hL := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  have hE : Z x = ((v*x-S x)/r)^2 := by
    change Real.exp (-2*A x) = _
    rw [show -2*A x = -A x + -A x by ring, Real.exp_add]
    have e : Real.exp (-A x) = (v*x-S x)/r := by
      change Real.exp (-Real.arsinh (S x/r)) = _
      rw [← Real.arsinh_neg, Real.exp_arsinh, neg_sq, ha]
      ring
    rw [e]; ring
  have hratio : 2*Z x/(1-Z x) = v*x/S x-1 := by
    apply (div_eq_iff h1.ne').2
    rw [hE]
    field_simp
    linear_combination (S x-v*x)*hss
  have hJ' : HasDerivAt (fun t => Real.log (1-Z t)) ((v*(S x)⁻¹)*(v*x/S x-1)) x := by
    apply hJ.congr_deriv
    change (1-Z x)⁻¹ * -(-2*(v*(S x)⁻¹)*Z x) = _
    rw [← hratio]; ring
  have hB : HasDerivAt (fun t => L t-2*(b*p)*Real.log (1-Z t)) (v*(S x)⁻¹*(2*(b*p))) x := by
    apply (hL.sub (hJ'.const_mul (2*(b*p)))).congr_deriv
    change 2*b*p*(v^2)*x/(Q x) - _ = _
    rw [show Q x = (S x)^2 from hss.symm]; field_simp; ring
  have hLi' : HasDerivAt (fun t => 2*(b*p)*Heads.realPolyLog 2 (Z t))
      (2*v*(S x)⁻¹*(L x-(L x-2*(b*p)*Real.log (1-Z x)))) x := by
    apply (hLi.const_mul (2*(b*p))).congr_deriv
    field_simp [hz.ne']; ring
  have h := (arcsinh_primitive hv hA hB hLi').congr_deriv (show (S x)⁻¹*L x = L x/S x by ring)
  convert h using 1
  funext t
  change (A t*(L t-2*(b*p)*Real.log (1-Z t))-b*p*(A t)^2+b*p*Heads.realPolyLog 2 (Z t))/v =
    (A t*(L t-2*(b*p)*Real.log (1-Z t))-b*p*(A t)^2+(2*(b*p)*Heads.realPolyLog 2 (Z t))/2)/v
  ring

end OSR.RubiExtension.Logarithms
