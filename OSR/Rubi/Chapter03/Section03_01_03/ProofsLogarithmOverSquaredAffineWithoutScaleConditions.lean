module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LogarithmParts

@[expose] public noncomputable section

/-! # A primitive of `1/(d+ex)^2` that does not divide by `d` or `e` alone -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The denominator `d²+e²` is nonzero whenever the real integrand is defined. -/
def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutRealScaleConditions : CalculusRule :=
  let x := Expr.var "x"
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let e := Expr.var "e"
  let n := Expr.var "n"
  let p := Expr.var "p"
  let w := Expr.app2 .add d (.app2 .mul e x)
  let s := Expr.app2 .add (.pow d (.int 2)) (.pow e (.int 2))
  let k := Expr.app2 .mul (.app2 .sub (.app2 .mul d x) e) (.pow (.app2 .mul s w) (.int (-1)))
  let u := Expr.app2 .add a (.app2 .mul b (.app1 .ln (.app2 .mul c (.pow x n))))
  { rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with
    id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutRealScaleConditions"
    conditions := []
    offCutComplex := []
    result := .app2 .sub (.app2 .mul k (.pow u p)) (.app2 .mul (.app2 .mul (.app2 .mul b n) p) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul k (.pow (.var "x") (.int (-1)))) (.pow u (.app2 .sub p (.int 1))))] }

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutRealScaleConditions_holds_real :
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutRealScaleConditions.HoldsForAllExponents .real := by
  intro env _ t hF
  let K := PowerDerivativeLaws.real
  let L := LogDerivativeLaws.real
  simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutRealScaleConditions,
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "p" = p at *
  have hz : ∀ v : ℝ, (d + e * v) ^ 2 ≠ 0 → d + e * v ≠ 0 := fun v h hw => h (by simp [hw])
  have h0 := hF.self_of_nhds
  have hw := h0.2.elim id (fun h => hz _ (K.ne_zero _ _ h))
  have hs : d ^ 2 + e ^ 2 ≠ 0 := by
    intro h
    have hd : d = 0 := by nlinarith [sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg d]
    exact hw (by simp [hd, he])
  refine ⟨hF.mono fun v h => ⟨⟨Or.inl ⟨hs, h.2.elim id (fun hp => hz _ (K.ne_zero _ _ hp))⟩, Or.inl (K.ne_zero _ _ h.1.1.1)⟩,
      h.1.1, ?_⟩, fun Φ hΦ => ⟨hF.mono fun _ h => ⟨Or.inl ⟨hs, h.2.elim id (fun hp => hz _ (K.ne_zero _ _ hp))⟩, h.1⟩, ?_⟩⟩
  · exact K.defined_of_eq_add_int (-1) h.1.2 (by simp; ring)
  · have hnum : HasDerivAt (fun v : ℝ => d * v - e) d t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).sub_const e
    have hden : HasDerivAt (fun v : ℝ => (d ^ 2 + e ^ 2) * (d + e * v)) ((d ^ 2 + e ^ 2) * e) t := by
      simpa only [mul_one] using ((((hasDerivAt_id' t).const_mul e).const_add d).const_mul (d ^ 2 + e ^ 2))
    have hW : HasDerivAt (fun v : ℝ => (d * v - e) * ((d ^ 2 + e ^ 2) * (d + e * v))⁻¹)
        ((d + e * t) ^ 2)⁻¹ t := by
      refine (hnum.fun_mul (hden.fun_inv (mul_ne_zero hs hw))).congr_deriv ?_
      field_simp
      ring
    have hU := deriv_add_ln_pow K L a b h0.1.1.1 h0.1.1.2
    have hP := hasDerivAt_pow_of_hasDerivAt K hU h0.1.2
    simp only [sub_eq_add_neg] at hΦ ⊢
    refine hasDerivAt_congr_of_forall_eq ((hW.fun_mul hP).sub (hΦ.const_mul (b * n * p))) (fun _ => by simp [Pi.sub_apply, sub_eq_add_neg]) ?_
    rw [show p + -1 = p - 1 from rfl, K.pow_sub_one _ (K.ne_zero _ _ h0.1.2)]
    ring

end OSR.Rubi
