module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
public import OSR.Toolkit.EllipticSextic
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.Elliptic

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- The real sextic angle integrates a constant plus an `x⁴` weight, without
    the printed coefficient equality or the removable singularity at zero. -/
def rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent : CalculusRule :=
  let u : Expr := .app2 .mul signedSexticCubeRoot (.pow (.var "x") (.int 2))
  let L : Expr := .app2 .add (.int 1) sexticRho
  let p : Expr := .app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul L u))
  let e : Expr := .app2 .mul (.var "d") (.pow (.pow signedSexticCubeRoot (.int 2)) (.int (-1)))
  let f : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))
  let S : Expr := .app2 .mul (.app1 .abs (.var "a"))
    (.pow (.app2 .mul (.app2 .mul (.int 2) realSexticR) (.var "a")) (.int (-1)))
  let φ : Expr := .app2 .mul (.int 2) (.app1 .arctan
    (.app2 .mul (.app2 .mul realSexticR (.var "x")) (.pow (.app2 .root realSexticP (.int 2)) (.int (-1)))))
  let m : Expr := .app2 .mul (.app2 .add (.int 2) sexticRho) (.pow (.int 4) (.int (-1)))
  let H : Expr := .app2 .mul (.app2 .mul (.var "x") (.app2 .root f (.int 2))) (.pow p (.int (-1)))
  let R : Expr := .app2 .mul (.app2 .mul (.app2 .mul e L) (.pow (.int 2) (.int (-1)))) H
  let E : Expr := .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) e) sexticRho)
    (.app2 .mul S (.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, m])))
  let F : Expr := .app2 .mul
    (.app2 .add (.var "c") (.app2 .mul (.app2 .mul e (.app2 .add sexticRho (.int (-1)))) (.pow (.int 2) (.int (-1)))))
    (.app2 .mul S (.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m])))
  { rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent"
    conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
    offCutReal := []
    offCutComplex := []
    result := .app2 .add (.app2 .add R E) F }

def rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent.heads : List HeadSemantics := [ellipticF, ellipticE]

/-- This replacement is valid on the full real integrand domain. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent.heads
      rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent .real := by
  refine ⟨by simp [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent.heads, AllHeadsHaveMeaning, ellipticF, ellipticE],
    fun E hE env hc t hF => ?_⟩
  have H := EllipticFHeadHasItsMeaning.real (fun h hm m hv => hE h (by simp_all [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent.heads]) m hv)
  have G := EllipticEHeadHasItsMeaning.real (fun h hm m hv => hE h (by simp_all [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent.heads]) m hv)
  have K := PowerDerivativeLaws.realWithHeads E
  have p6 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 6 = u ^ 6 := by simpa using K.pow_int u 6
  have p4 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 4 = u ^ 4 := by simpa using K.pow_int u 4
  simp only [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent,
    rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, sexticRatio, signedSexticCubeRoot,
    realSexticR, realSexticP, sexticRho, H.val, H.dom, G.val, G.dom, Function.update_self, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, K.pow_neg_one, K.pow_two, p4, p6, Int.cast_ofNat, Int.cast_one,
    Int.cast_neg, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    one_mul, and_true, true_and] at hc hF ⊢
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
    intValue?_neg_one_real, show intValue? (6 : ℝ) = some 6 from (intValue?_eq_some_iff _ _).mpr (by norm_num)] at hc hF
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have ha := hc.1
  have hb := hc.2
  let k := b * a⁻¹ * |b * a⁻¹|⁻¹ * |b * a⁻¹| ^ (3⁻¹ : ℝ)
  let ρ := b * |b|⁻¹ * √3
  obtain ⟨hk, hρ, hr⟩ := real_sextic_constants ha hb
  change k ^ 3 = b * a⁻¹ at hk
  change ρ ^ 2 = 3 at hρ
  change 0 < a * ρ * k at hr
  have hA : ∀ x : ℝ, a + b * x ^ 6 = a * (1 + (k * x ^ 2) ^ 3) := by
    intro x
    rw [mul_pow, hk]
    field_simp [ha]
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 6 := by
    filter_upwards [hF.1, hF.2] with x hx hx'
    have h0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx'
    exact lt_of_le_of_ne hx (fun hz => h0 (by rw [← hz, Real.sqrt_zero]))
  have hrad : ∀ᶠ x in 𝓝 t, 0 < a * (1 + k * x ^ 2) ∧ 0 < a * (1 + (1 + ρ) * (k * x ^ 2)) :=
    hp.mono fun x hx => real_sextic_radicands_pos hr ((hA x) ▸ hx)
  let e := d * (k ^ 2)⁻¹
  have k0 : k ≠ 0 := right_ne_zero_of_mul hr.ne'
  have deriv := hasDerivAt_elliptic_sextic_weighted_real (c := c) (e := e) hρ hr ((hA t) ▸ hp.self_of_nhds)
  constructor
  · filter_upwards [hp, hrad] with x hx hxp
    have hq := abs_pos.mpr (mul_ne_zero hb (inv_ne_zero ha))
    have hthird : (PowerExtension.realWithHeads E).powDefined |b * a⁻¹| 3⁻¹ := .inl hq
    have hm : (2 + ρ) / 4 < 1 := by nlinarith [sq_nonneg (ρ - 2)]
    have h4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h6 : intValue? (6 : ℝ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
      intValue?_neg_one_real, h4, h6, ha, hb, hq.ne', hthird, PowerExtension.realWithHeads, PowerExtension.real,
      div_eq_mul_inv]
    norm_num [k, ρ] at hr hxp hm
    have hR := (Real.sqrt_pos.2 hr).ne'
    have hP := (Real.sqrt_pos.2 hxp.1).ne'
    have hd : (2 + b * |b|⁻¹ * √3) * (1 / 4) < 1 := by simpa only [div_eq_mul_inv, one_mul] using hm
    have hEdom (φ : ℝ) : RealEllipticEDomain φ ((2 + b * |b|⁻¹ * √3) * (1 / 4)) := Or.inl hd.le
    have hFdom (φ : ℝ) := realEllipticDomain_of_lt_one hd φ
    have hden := hxp.2
    exact ⟨⟨⟨hx.le, Or.inr (Or.inl hden)⟩,
      ⟨⟨hr.le, Or.inl hR⟩, ⟨hr.le, hxp.1.le, Or.inl hP⟩, hEdom _⟩⟩,
      ⟨⟨hr.le, Or.inl hR⟩, ⟨hr.le, hxp.1.le, Or.inl hP⟩, hFdom _⟩⟩
  · simp only [hA, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_two_real]
    convert deriv using 1
    · funext v
      simp only [sub_eq_add_neg, div_eq_mul_inv, neg_one_mul, one_mul, e, k, ρ, neg_mul]
    · have he : e * (k * t ^ 2) ^ 2 = d * t ^ 4 := by dsimp [e]; field_simp [k0]
      simp only [he, div_eq_mul_inv]

/-- At `a = b = 1`, the corrected formula includes `x = 0`. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent env 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent, Condition.Holds, Defined, eval]
  · have h6 : intValue? (6 : ℝ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    have h4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    refine .of_forall fun x => ?_
    have h : 0 < (1 : ℝ) + x ^ 6 := by positivity
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedFormRealArctangent,
      rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.real,
      h4, h6, intValue?_two_real, intValue?_neg_one_real, h.le, (Real.sqrt_pos.2 h).ne']

end OSR.Rubi
