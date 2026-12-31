module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombination
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Reciprocal affine coordinates for balanced quadratic powers

For `m+2p+2=0`, the inverse Jacobian of `u=e/(d+ex)` cancels
exactly the remaining power of `u`. The residual is a quadratic to
the original order `p`. Neither roots of the quadratic nor a
hypergeometric parameter are introduced.
-/

namespace OSR.Toolkit.BalancedAffineReciprocal
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev power := Expr.pow
abbrev squareExpr (K : Expr) := power K (z 2)
abbrev inv (K : Expr) := power K (z (-1))
abbrev neg (K : Expr) := mul (z (-1)) K
abbrev absE := Expr.app1 .abs
abbrev linear := add (v "d") (mul (v "e") (v "x"))
abbrev quadraticExpr (full : Bool) := add (if full then add (v "a") (mul (v "b") (v "x")) else v "a")
  (mul (v "c") (squareExpr (v "x")))
abbrev source (full : Bool) := mul (power linear (v "m")) (power (quadraticExpr full) (v "p"))
abbrev balance : Condition := .eq (add (add (v "m") (mul (z 2) (v "p"))) (z 2)) (z 0)
abbrev noninteger : Condition := .nint (v "p")
abbrev movingTests : List Condition := [balance, noninteger, .ne (v "e") (z 0)]
abbrev stationaryTests : List Condition := [.eq (v "e") (z 0)]
abbrev coordinate := mul (v "e") (inv linear)
abbrev linearImage := add (z 1) (neg (mul (mul (v "d") (inv (v "e"))) (v "x")))
abbrev radicand (full : Bool) := add
  (if full then add (mul (v "a") (squareExpr (v "x"))) (mul (mul (v "b") (v "x")) linearImage)
   else mul (v "a") (squareExpr (v "x"))) (mul (v "c") (squareExpr linearImage))
abbrev factor := neg (mul (power (absE (v "e")) (v "m"))
  (mul (power linear (v "m")) (inv (power (absE linear) (v "m")))))

/-- Homogenize the source quadratic in the reciprocal coordinate.
The formula does not divide by any quadratic coefficient. -/
theorem quadratic_pullback (a b c d e x : ℝ) (he : e ≠ 0) (hL : d+e*x ≠ 0) :
    let u := e*(d+e*x)⁻¹
    let t := 1 + -1*(d*e⁻¹*u)
    a*u^2 + b*u*t + c*t^2 = u^2*(a+b*x+c*x^2) := by
  dsimp
  field_simp
  ring

/-- The Jacobian uses the square of the reciprocal coordinate. -/
theorem coordinate_deriv {d e x : ℝ} (hL : d+e*x ≠ 0) :
    HasStrictDerivAt (fun w : ℝ => e*(d+e*w)⁻¹) (-(e*(d+e*x)⁻¹)^2) x := by
  have h : HasStrictDerivAt (fun w : ℝ => d+e*w) e x := by
    simpa using (((hasStrictDerivAt_id x).const_mul e).const_add d)
  have h' := ((hasStrictDerivAt_inv hL).comp x h).const_mul e
  exact h'.congr_deriv (by rw [mul_pow, inv_pow]; ring)

/-- The local sign factor is the only branch information needed in
the prefactor. The quadratic power never changes branch. -/
theorem balanced_jacobian_of_defined {L U e quadraticExpr m p S : ℝ} (hL : L ≠ 0) (he : e ≠ 0)
    (hU : U = e*L⁻¹) (hQ : 0 < quadraticExpr ∨ ∃ n : ℤ, p = n) (hm : m+2*p+2=0)
    (hs : L^m = S * |L|^m) :
    L^m * quadraticExpr^p = (-(|e|^m*S)) * ((U^2*quadraticExpr)^p * (-(U^2))) := by
  have hU0 : U ≠ 0 := by rw [hU]; exact mul_ne_zero he (inv_ne_zero hL)
  have A := abs_pos.2 hL
  have B := abs_pos.2 hU0
  have hproduct : |L| * |U| = |e| := by
    rw [hU, abs_mul, abs_inv]
    field_simp [A.ne']
  have hscales : |L|^m * |U|^m = |e|^m := by
    rw [← Real.mul_rpow A.le B.le, hproduct]
  have hsq : U^2 = |U|^2 := (sq_abs U).symm
  have hpow : (U^2*quadraticExpr)^p = |U|^(2*p)*quadraticExpr^p := by
    have E : (U^2*quadraticExpr)^p = (U^2)^p*quadraticExpr^p := by
      rcases hQ with h | ⟨n, rfl⟩
      · exact Real.mul_rpow (sq_nonneg _) h.le
      · simp only [Real.rpow_intCast, mul_zpow]
    rw [E, hsq, ← Real.rpow_natCast, ← Real.rpow_mul B.le]
    norm_num
  have hpow2 : |U|^(2*p)*U^2 = (|U|^m)⁻¹ := by
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_add B, show 2*p+(2:ℕ) = -m by push_cast; linarith,
      Real.rpow_neg B.le]
  rw [hpow, hs, ← hscales]
  calc
    _ = S * |L|^m * quadraticExpr^p := rfl
    _ = (|L|^m * |U|^m * S) * quadraticExpr^p * (|U|^m)⁻¹ := by
      field_simp [(Real.rpow_pos_of_pos B _).ne']
    _ = _ := by rw [← hpow2]; ring

theorem balanced_jacobian {L U e quadraticExpr m p S : ℝ} (hL : L ≠ 0) (he : e ≠ 0)
    (hU : U = e*L⁻¹) (hQ : 0 < quadraticExpr) (hm : m+2*p+2=0)
    (hs : L^m = S * |L|^m) :
    L^m * quadraticExpr^p = (-(|e|^m*S)) * ((U^2*quadraticExpr)^p * (-(U^2))) :=
  balanced_jacobian_of_defined hL he hU (.inl hQ) hm hs

/-- Moving affine factor: the quadratic residual carries no discriminant guard. -/
def movingRule (r : CalculusRule) (full : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "ByReciprocalAffine", shape := .antiderivSubst, conditions := movingTests,
    result := mul factor (v "I1"), integrals := [("I1", power (radicand full) (v "p"))],
    substs := [("I1", coordinate)], offCutReal := [], offCutComplex := [], excluded := []}

/-- Stationary affine factor: only the constant weight is removed. -/
def stationaryRule (r : CalculusRule) (full : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "WithStationaryAffine", shape := .antiderivRec, conditions := stationaryTests,
    result := mul (power (v "d") (v "m")) (v "I1"), integrals := [("I1", power (quadraticExpr full) (v "p"))],
    substs := [], offCutReal := [], offCutComplex := [], excluded := []}

theorem movingRule_holds_real_of_conditions (r : CalculusRule) (full : Bool) {cs : List Condition}
    (hx : r.x = "x") (hb : r.body = source full)
    (tests : ∀ env, AllConditionsHold FieldInterpretation.real PowerExtension.real env cs →
      env "m" + 2 * env "p" + 2 = 0 ∧ env "e" ≠ 0) :
    { movingRule r full with conditions := cs }.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [movingRule, CalculusRule.HoldsOffAllCuts, hx, hb]
  let laws := InterpretationLaws.real
  refine laws.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(laws.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (laws.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t ht => ?_
  let L (x : ℝ) := env "d"+env "e"*x
  let B := if full then env "b" else 0
  let R (x : ℝ) := env "a"+B*x+env "c"*x^2
  let U (x : ℝ) := env "e"*(L x)⁻¹
  let m := env "m"
  let p := env "p"
  obtain ⟨hm, he⟩ := tests env hc
  have ds : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (L x) m ∧
      PowerExtension.real.powDefined (R x) p := by
    filter_upwards [ht] with x hx
    have h := hx.1
    cases full <;> simp only [source, quadraticExpr, linear, power, v, z, mul, add, squareExpr, Bool.false_eq_true, ite_false, ite_true] at h <;>
      read_rule at h <;> simpa [L, R, B, m, p] using h
  obtain ⟨S, hS⟩ := eventually_rpow_eq_const_mul_abs_rpow
    (show ContinuousAt L t by dsimp [L]; fun_prop) ((real_pow_defined_iff _ _).1 ds.self_of_nhds.1)
  refine ⟨-(|env "e"|^m*S), fun x => -(U x)^2, ?_⟩
  filter_upwards [ds, hS] with x ⟨dL, dR⟩ ⟨hL, hS⟩
  have hR := (real_pow_defined_iff _ _).1 dR
  have hU : U x ≠ 0 := mul_ne_zero he (inv_ne_zero hL)
  have hD := coordinate_deriv (d := env "d") (e := env "e") hL
  have hq := quadratic_pullback (env "a") B (env "c") (env "d") (env "e") x he hL
  have hP : PowerExtension.real.powDefined ((U x)^2*R x) p :=
    (real_pow_defined_iff _ _).2 (hR.imp (mul_pos (sq_pos_of_ne_zero hU))
      (fun ⟨hz, hi⟩ => ⟨mul_ne_zero (pow_ne_zero 2 hU) hz, hi⟩))
  have eAbs := abs_pos.2 he
  have lAbs := abs_pos.2 hL
  have dE : PowerExtension.real.powDefined |env "e"| m := (real_pow_defined_iff _ _).2 (.inl eAbs)
  have dA : PowerExtension.real.powDefined |L x| m := (real_pow_defined_iff _ _).2 (.inl lAbs)
  have hF : -( |env "e"|^m * ((L x)^m * (|L x|^m)⁻¹)) = -(|env "e"|^m*S) := by
    rw [hS]
    field_simp [(Real.rpow_pos_of_pos lAbs m).ne']
  have hJ := balanced_jacobian_of_defined hL he (show U x = env "e"*(L x)⁻¹ by rfl) (hR.imp id And.right) hm hS
  cases full <;> simp only [factor, coordinate, radicand, linearImage, source, quadraticExpr, linear, absE,
    neg, inv, power, v, z, mul, add, squareExpr, Bool.false_eq_true, ite_false, ite_true] <;> read_rule
  all_goals
    simp only [real_abs_defined, real_interpretation_abs_eq, Toolkit.real_pow_eq, neg_one_mul, true_and]
    have hf : U x = env "e"*(env "d"+env "e"*x)⁻¹ := rfl
    rw [← hf]
    dsimp only at hq
    simp only [B, Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero, neg_one_mul] at hq
    rw [← hf] at hq
    rw [hq]
    exact ⟨⟨hL, hD, neg_ne_zero.mpr (pow_ne_zero _ hU)⟩,
      ⟨⟨dE, dL, dA, (Real.rpow_pos_of_pos lAbs m).ne'⟩, hF⟩, ⟨by aesop, by simpa [R, B, p] using hP⟩, by simpa [L, R, B, m, p] using hJ⟩

theorem movingRule_holds_real (r : CalculusRule) (full : Bool)
    (hx : r.x = "x") (hb : r.body = source full) :
    (movingRule r full).HoldsForAllExponents .real :=
  movingRule_holds_real_of_conditions r full hx hb (fun _ hc => ⟨by simpa [exprValue] using hc.1.2.2,
    by simpa [exprValue] using hc.2.2.1.2.2⟩)

theorem stationaryRule_holds_real (r : CalculusRule) (full : Bool)
    (hx : r.x = "x") (hb : r.body = source full) :
    (stationaryRule r full).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [stationaryRule, CalculusRule.HoldsOffAllCuts, hx, hb]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, by decide⟩ ?_
  intro env hc t _
  have he : env "e" = 0 := by simpa [exprValue] using hc.1.2.2
  refine ⟨(env "d")^(env "m"), Eventually.of_forall fun x h => ?_⟩
  cases full <;> simp only [source, quadraticExpr, linear, power, v, z, mul, add, squareExpr, Bool.false_eq_true, ite_false, ite_true] at * <;>
    read_rule at h ⊢ <;> simp only [he, zero_mul, add_zero, Toolkit.real_pow_eq, and_true] at h ⊢ <;>
    exact ⟨h.2, h.1⟩

end OSR.Toolkit.BalancedAffineReciprocal
