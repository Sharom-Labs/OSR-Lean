module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.CosecantRootPair
import OSR.Toolkit.EllipticRoot

import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.RootQuotient

noncomputable section

/-! A real closed form for the cosecant power times a square root, including where the square root vanishes. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_regularized_cosecant_power {S C : ℝ → ℝ} {a b c d f m t C' : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hcross : b*c+a*d=0)
    (hs : HasDerivAt S (-(S t*C t*f)) t) (hC : HasDerivAt C C' t)
    (hU : PowerExtension.real.powDefined (a+b*S t) m)
    (hUV : ∀ᶠ v in 𝓝 t, 0 ≤ c+d*S v ∧ (a+b*S v)*(c+d*S v) = -(a*c)*C v^2) :
    let U := fun v => a+b*S v
    let V := fun v => c+d*S v
    let L := 2*|a|
    let p := m+1/2
    let w := fun v => V v/(2*c)
    let r := fun v => |U v|/L
    let z := fun v => 1-r v
    let J := fun v => (U v)^m / |U v|^m
    HasDerivAt (fun v => -(L^p*a/(2*b*f)) *
      (C v * Real.sqrt (V v) / Real.sqrt |U v|) * J v * ((2-w v)/(1+r v)) *
      realHypergeometric2F1 (1-p) 1 2 (z v)) (S t * (U t)^m * Real.sqrt (V t)) t := by
  dsimp only
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let L := 2*|a|
  let p := m+1/2
  let w := fun v => V v/(2*c)
  let r := fun v => |U v|/L
  let z := fun v => 1-r v
  let J := fun v => (U v)^m / |U v|^m
  let A := fun v => Real.sqrt |U v|
  let B := fun v => Real.sqrt (V v)
  have hL : 0 < L := mul_pos two_pos (abs_pos.mpr ha)
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hu0 : U t ≠ 0 := PowerDerivativeLaws.real.ne_zero _ _ hU
  obtain ⟨hV, hUVt⟩ := hUV.self_of_nhds
  have hR : 0 < r t := div_pos (abs_pos.mpr hu0) hL
  have hz : z t < 1 := by dsimp only [z]; linarith
  have hwR (v : ℝ) : 1 - w v = U v/(2*a) := by
    dsimp [w,V,U]
    field_simp [ha,hc]
    linear_combination -(S v)*hcross
  have haW (v : ℝ) : |1 - w v| = r v := by
    rw [hwR,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hzW (v : ℝ) : z v = w v * (2-w v)/(1+r v) := by
    symm
    apply (div_eq_iff (show 1+r v ≠ 0 from ne_of_gt (by dsimp [r]; positivity))).2
    have e := sq_abs (1-w v)
    rw [haW v] at e
    dsimp only [z]
    linear_combination e
  have hn : ¬IsNonpositiveInteger (1 : ℝ) := by
    rintro ⟨k,hk⟩
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨F',hFd,hFe⟩ := realHypergeometric2F1_deriv (a := 1-p) hn (.inl hz)
  have hFe' : z t * F' + realHypergeometric2F1 (1-p) 1 2 (z t) = (r t)^(p-1) := by
    simpa only [show (1:ℝ)+1=2 by norm_num, one_mul, show -(1-p)=p-1 by ring, z, sub_sub_cancel] using hFe
  have hFd' : HasDerivAt (realHypergeometric2F1 (1-p) 1 2) F' (z t) := by simpa only [show (1:ℝ)+1=2 by norm_num] using hFd
  obtain ⟨ε, _, hε⟩ := exists_ne_zero_eventually_abs_eq_mul hu.continuousAt hu0
  have hεt : |U t| = ε * U t := hε.self_of_nhds
  have hAbs : HasDerivAt (fun v => |U v|) (ε * (b * -(S t*C t*f))) t := (hu.const_mul ε).congr_of_eventuallyEq hε
  have hrd : HasDerivAt r (ε * (b * -(S t*C t*f))/L) t := hAbs.div_const L
  have hzd : HasDerivAt z (-(ε * (b * -(S t*C t*f))/L)) t := hrd.const_sub 1
  have hG : HasDerivAt (fun v => z v * realHypergeometric2F1 (1-p) 1 2 (z v))
      (-(ε * (b * -(S t*C t*f))/L) * (r t)^(p-1)) t := by
    refine (hzd.fun_mul (hFd'.comp t hzd)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [← hFe']
    ring
  obtain ⟨j,hj⟩ := eventually_rpow_eq_const_mul_abs_rpow hu.continuousAt hU
  have hJ : ∀ᶠ v in 𝓝 t, J v = j := hj.mono fun v hv =>
    (div_eq_iff (Real.rpow_pos_of_pos (abs_pos.mpr hv.1) m).ne').2 hv.2
  have hA : DifferentiableAt ℝ A t := hAbs.differentiableAt.sqrt (abs_ne_zero.mpr hu0)
  have ha0 : A t ≠ 0 := (Real.sqrt_pos_of_pos (abs_pos.mpr hu0)).ne'
  have hB : ContinuousAt B t := Real.continuous_sqrt.continuousAt.comp hv.continuousAt

  -- At a zero of the radicand, the cotangent also vanishes; differentiating the root is unnecessary.
  by_cases hv0 : V t = 0
  · have hb0 : B t = 0 := by simp [B,hv0]
    have hC0 : C t = 0 := by
      change U t * V t = -(a*c)*C t^2 at hUVt
      rw [hv0,mul_zero,eq_comm,mul_eq_zero] at hUVt
      exact Classical.byContradiction fun h0 => hUVt.elim (fun h => (neg_ne_zero.mpr (mul_ne_zero ha hc)) h) (pow_ne_zero 2 h0)
    let F := fun v => realHypergeometric2F1 (1-p) 1 2 (z v)
    let q := fun v => (2-w v)/(1+r v)
    have hD := hasDerivAt_mul_continuous_of_eq_zero hC hB hC0 hb0
    have hD' := (((hD.fun_div hA.hasDerivAt ha0).const_mul (-(L^p*a/(2*b*f))*j)).fun_mul
      (((hv.div_const (2*c)).const_sub 2).fun_div (hrd.const_add 1)
        (by have := hR; linarith))).fun_mul (hFd'.comp t hzd)
    refine (hD'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change _ = S t * (U t)^m * B t
      simp [hb0,hC0]
    · filter_upwards [hJ] with v hvj
      dsimp only [Function.comp_apply]
      change -(L^p*a/(2*b*f))*(C v*B v/A v)*J v*q v*F v =
        -(L^p*a/(2*b*f))*j*(C v*B v/A v)*q v*F v
      rw [hvj]
      ring
  · have hVp := lt_of_le_of_ne hV (Ne.symm hv0)
    -- Off the zeros, the prefactor of z × ₂F₁ is locally constant.
    let M := fun v => C v * (2*c) / (B v * A v)
    have hb0 : B t ≠ 0 := (Real.sqrt_pos_of_pos hVp).ne'
    have hM : ContinuousAt M t := (hC.continuousAt.mul_const (2*c)).div
      (hB.mul hA.continuousAt) (mul_ne_zero hb0 ha0)
    have hMt : ∀ᶠ v in 𝓝 t, M v = M t := by
      refine eventually_const_of_sq hM (K := -(4*c*ε/a)) ?_ ?_
      · have he0 : ε ≠ 0 := fun h => (abs_ne_zero.mpr hu0) (by rw [hεt,h,zero_mul])
        exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) he0) ha)
      · filter_upwards [hUV, hε, hB.eventually_ne hb0, hA.continuousAt.eventually_ne ha0] with v h hεv hBv hAv
        have h1 : A v ^ 2 = |U v| := Real.sq_sqrt (abs_nonneg _)
        have h2 : B v ^ 2 = V v := Real.sq_sqrt h.1
        have e : ε^2 = 1 := by
          have he := sq_abs (U t)
          rw [hεt, mul_pow] at he
          exact (mul_left_inj' (pow_ne_zero 2 hu0)).mp (by simpa only [one_mul] using he)
        dsimp only [M]
        rw [div_pow, mul_pow (B v), h1,h2,hεv]
        have he0 : ε ≠ 0 := by rintro rfl; norm_num at e
        have hvv : V v ≠ 0 := fun h0 => pow_ne_zero 2 hBv (h2.trans h0)
        have huv : U v ≠ 0 := fun h0 => pow_ne_zero 2 hAv (by rw [h1,h0,abs_zero])
        apply (div_eq_iff (mul_ne_zero hvv (mul_ne_zero he0 huv))).2
        change (C v * (2*c))^2 = -(4*c*ε/a)*(V v*(ε*U v))
        rw [show V v * (ε * U v) = ε * (U v * V v) by ring, h.2]
        field_simp [ha]
        ring_nf; rw [e]; ring

    have hK := hG.const_mul (-(L^p*a/(2*b*f)) * j * M t)
    refine (hK.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have hre : (r t)^(p-1) = |U t|^(p-1) / L^(p-1) := Real.div_rpow (abs_nonneg _) hL.le _
      have hLp : L^p = L^(p-1)*L := by
        conv_rhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL]; congr 1; ring
      have hAt : A t ^ 2 = |U t| := Real.sq_sqrt (abs_nonneg _)
      have hBt : B t ^ 2 = V t := Real.sq_sqrt hV
      have hAm : |U t|^m = |U t|^(p-1) * A t := by
        dsimp only [A]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (abs_pos.mpr hu0)]
        congr 1
        dsimp only [p]; ring
      change -(L^p*a/(2*b*f))*j*M t * (-(ε*(b*-(S t*C t*f))/L) * (r t)^(p-1)) = S t * (U t)^m * B t
      rw [hre,hLp,hj.self_of_nhds.2,hAm]
      dsimp only [M]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hL (p-1)), hL.ne', hb0, ha0, hb, hf]
      rw [hAt,hBt,hεt]
      linear_combination -ε*j*S t*hUVt
    · filter_upwards [hMt,hJ,hB.eventually_ne hb0,hA.continuousAt.eventually_ne ha0,hUV] with v hMv hvj hBv hAv hVv
      change -(L^p*a/(2*b*f))*(C v*B v/A v)*J v*((2-w v)/(1+r v))*
        realHypergeometric2F1 (1-p) 1 2 (z v) =
        -(L^p*a/(2*b*f))*j*M t*(z v*realHypergeometric2F1 (1-p) 1 2 (z v))
      rw [← hMv, ← hvj]
      conv_rhs => rw [show z v * realHypergeometric2F1 (1-p) 1 2 (z v) =
        (w v * (2-w v)/(1+r v))*realHypergeometric2F1 (1-p) 1 2 (z v) from
          congrArg (· * realHypergeometric2F1 (1-p) 1 2 (z v)) (hzW v)]
      dsimp only [M,w]
      have hVeq : V v = B v^2 := (Real.sq_sqrt hVv.1).symm
      rw [hVeq]
      field_simp [hBv,hAv,hc, show 1+r v ≠ 0 from ne_of_gt (by dsimp [r]; positivity)]

@[expose] public section

def cosecantPowerRootResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let f := Expr.var "f"
  let m := Expr.var "m"
  let θ := Expr.app2 .add (.var "e") (.app2 .mul f (.var "x"))
  let s := Expr.app1 .csc θ
  let u := Expr.app2 .add a (.app2 .mul b s)
  let v := Expr.app2 .add c (.app2 .mul d s)
  let absU := Expr.app1 .abs u
  let L := Expr.app2 .mul (.int 2) (.app1 .abs a)
  let p := Expr.app2 .add m (.app2 .div (.int 1) (.int 2))
  let w := Expr.app2 .div v (.app2 .mul (.int 2) c)
  let r := Expr.app2 .div absU L
  let z := Expr.app2 .sub (.int 1) r
  let j := Expr.app2 .div (.pow u m) (.pow absU m)
  let k := Expr.app1 .neg (.app2 .div (.app2 .mul (.pow L p) a) (.app2 .mul (.app2 .mul (.int 2) b) f))
  let F := Expr.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [.app2 .sub (.int 1) p, .int 1, .int 2, z])
  let rad := Expr.app2 .div (.app2 .mul (.app1 .cot θ) (.app2 .root v (.int 2))) (.app2 .root absU (.int 2))
  let q := Expr.app2 .div (.app2 .sub (.int 2) w) (.app2 .add (.int 1) r)
  .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul k rad) j) q) F

/-- The real hypergeometric primitive with the original conditions and no new exclusions. -/
def rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized : CalculusRule :=
  { rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized"
    result := cosecantPowerRootResult }

noncomputable def rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized.heads : List HeadSemantics := [Heads.hypergeometric2F1]

theorem rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized_holds_real : rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized.HoldsForAllExponentsWithHeads
    rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (List.mem_singleton_self _) hE
  intro env hcs t hF
  simp [rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized,rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm,cosecantPowerRootResult,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,evalArgumentsWithPowers,DefinedArgumentsWithPowers,
    K.pow_neg_one,K.pow_two,H.head,H.dom,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hx,hq,_,hf,ha,hb,_,hc,_⟩ := hcs
  let θ := fun v : ℝ => e+f*v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, PowerExtension.real.powDefined (U v) m := hF.1.2
  have hV : ∀ᶠ v in 𝓝 t, 0 ≤ V v := hF.2.2
  obtain ⟨hs,hk,hp⟩ := cosecant_root_data hx hq ha hsin
  have hD := hasDerivAt_regularized_cosecant_power ha hb hc hf hx hs hk hU.self_of_nhds (hV.and hp)
  have hhead (A z : ℝ) : E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [A,1,2,z] = realHypergeometric2F1 A 1 2 z :=
    H.head A 1 2 z
  have hdom (A z : ℝ) : E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [A,1,2,z] ↔
      Hypergeometric2F1Domain (· < 1) A 1 2 z := H.dom A 1 2 z
  have hLa : 0 < 2 * |a| := mul_pos two_pos (abs_pos.mpr ha)
  have hUp : ∀ᶠ v in 𝓝 t, 0 < |U v| := hU.mono fun _ h =>
    abs_pos.mpr (PowerDerivativeLaws.real.ne_zero _ _ h)
  refine ⟨?_, ?_⟩
  · repeat' first | assumption | apply And.intro
    · exact .inl hLa
    · exact hUp.mono fun _ h => abs_pos.mp h
    · exact hUp.mono fun _ h => .inl h
    · exact hUp.mono fun _ h => (Real.rpow_pos_of_pos h _).ne'
    · exact hUp.mono fun _ h => (add_pos one_pos (div_pos h hLa)).ne'
    · filter_upwards [hUp] with v hv
      apply (hdom _ _).2
      refine .inl ⟨by norm_num, ?_, .inl ?_⟩
      · rintro ⟨k,h⟩
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      · have hp := div_pos hv hLa
        change 1 - |U v| / (2 * |a|) < 1
        linarith
  · simpa [hhead,realWithHeads_pow_eq,S,C,θ,one_div,neg_mul] using hD

/-- The original integrand is defined near the turning point with `a = b = d = f = m = 1`,
`c = -1`, `e = π/2`, and `x = 0`. -/
theorem rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized_instance :
    let R := rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "c" then -1 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized,
      rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,powerExpression,integerExpression,variableExpression,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,K.pow_neg_one,intValue?_two_real,intValue?_neg_one_real,FieldInterpretation.real]
  · have h : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 2 + v)) 0 := by fun_prop
    have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.sin (Real.pi / 2 + v) :=
      h.eventually (Ioi_mem_nhds (by simp))
    filter_upwards [hp] with v hv
    have hi : 1 ≤ (Real.sin (Real.pi / 2 + v))⁻¹ := (one_le_inv₀ hv).2 (Real.sin_le_one _)
    have hu : 0 < 1 + (Real.sin (Real.pi / 2 + v))⁻¹ := by linarith
    have hV : 0 ≤ -1 + (Real.sin (Real.pi / 2 + v))⁻¹ := by linarith
    simp [rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedFormRegularized,
      rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
      DefinedWithPowers,evalWithPowers,K.pow_neg_one,FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,
      RealFunctions.csc,one_div,hv.ne',hu.le,hV,PowerExtension.real,hu]

end
end OSR.Rubi
