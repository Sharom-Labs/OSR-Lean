module

public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticSextic

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

def sexticRatio : Expr := .app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))
def signedSexticCubeRoot : Expr := .app2 .mul
  (.app2 .mul sexticRatio (.pow (.app1 .abs sexticRatio) (.int (-1))))
  (.pow (.app1 .abs sexticRatio) (.pow (.int 3) (.int (-1))))
def sexticRho : Expr := .app2 .mul
  (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b")) (.int (-1)))) (.app2 .root (.int 3) (.int 2))
def realSexticR : Expr := .app2 .root
  (.app2 .mul (.app2 .mul (.var "a") sexticRho) signedSexticCubeRoot) (.int 2)
def realSexticP : Expr := .app2 .mul (.var "a")
  (.app2 .add (.int 1) (.app2 .mul signedSexticCubeRoot (.pow (.var "x") (.int 2))))

/-- Use the doubled arctangent and the signed real cube root. The auxiliary `s`
    cancels, and neither the formula nor its derivative divides by `x`. -/
def rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent : CalculusRule :=
  { rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent"
    conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
    result := .app2 .mul
      (.app2 .mul (.app1 .abs (.var "a"))
        (.pow (.app2 .mul (.app2 .mul (.int 2) realSexticR) (.var "a")) (.int (-1))))
      (.head ⟨"rubi1", "EllipticF"⟩ (.args
        [.app2 .mul (.int 2) (.app1 .arctan
          (.app2 .mul (.app2 .mul realSexticR (.var "x")) (.pow (.app2 .root realSexticP (.int 2)) (.int (-1))))),
         .app2 .mul (.app2 .add (.int 2) sexticRho) (.pow (.int 4) (.int (-1)))])) }

def rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent.heads : List HeadSemantics := [ellipticF]

private theorem real_sextic_constants {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let z := b * a⁻¹
    let k := z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)
    let ρ := b * |b|⁻¹ * √3
    k ^ 3 = z ∧ ρ ^ 2 = 3 ∧ 0 < a * ρ * k := by
  dsimp only
  let z := b * a⁻¹
  have hz : z ≠ 0 := mul_ne_zero hb (inv_ne_zero ha)
  have hp := abs_pos.mpr hz
  have k3 := (rpow_thirds hp).2.2.1
  have kpos := (rpow_thirds hp).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · change (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) ^ 3 = z
    rw [mul_pow, mul_pow, k3, inv_pow]
    rcases abs_choice z with h | h <;> rw [h] <;> field_simp [hz]
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), inv_pow, sq_abs]
    field_simp [hb]
  · change 0 < a * (b * |b|⁻¹ * √3) * (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ))
    have he : a * (b * |b|⁻¹ * √3) * (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) =
        b ^ 2 * (|b|⁻¹ * √3 * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) := by
      dsimp only [z]; field_simp [ha, abs_ne_zero.mpr hb, abs_ne_zero.mpr hz]
    rw [he]
    positivity

/-- This replacement is valid on the full real integrand domain. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent.heads
      rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have H := EllipticFHeadHasItsMeaning.real hE
  have K := PowerDerivativeLaws.realWithHeads E
  have p6 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 6 = u ^ 6 := by simpa using K.pow_int u 6
  simp only [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent,
    rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, sexticRatio, signedSexticCubeRoot,
    realSexticR, realSexticP, sexticRho, H.val, H.dom, Function.update_self, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, K.pow_neg_one, K.pow_two, p6, Int.cast_ofNat, Int.cast_one,
    Int.cast_neg, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    one_mul, and_true, true_and] at hc hF ⊢
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
    intValue?_neg_one_real, show intValue? (6 : ℝ) = some 6 from (intValue?_eq_some_iff _ _).mpr (by norm_num)] at hc hF
  generalize env "a" = a, env "b" = b at *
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
  have hp' : ∀ᶠ x in 𝓝 t, 0 < a * (1 + k * x ^ 2) := by
    refine hp.mono fun x hx => ?_
    rw [hA] at hx
    have hq : 0 < 1 - k * x ^ 2 + (k * x ^ 2) ^ 2 := by nlinarith [sq_nonneg (k * x ^ 2 - 1 / 2)]
    apply (mul_pos_iff_of_pos_right hq).1
    convert hx using 1
    ring
  have d := hasDerivAt_ellipticF_sextic_real hρ hr ((hA t) ▸ hp.self_of_nhds)
  constructor
  · filter_upwards [hp'] with x hx
    have hq := abs_pos.mpr (mul_ne_zero hb (inv_ne_zero ha))
    have hthird : (PowerExtension.realWithHeads E).powDefined |b * a⁻¹| 3⁻¹ := .inl hq
    have hm : (2 + ρ) / 4 < 1 := by nlinarith [sq_nonneg (ρ - 2)]
    have h4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
      intValue?_neg_one_real, h4, ha, hb, hq.ne', hthird, PowerExtension.realWithHeads, PowerExtension.real,
      div_eq_mul_inv]
    norm_num [k, ρ] at hr hx hm
    exact ⟨⟨hr.le, Or.inl (Real.sqrt_pos.2 hr).ne'⟩, ⟨hr.le, hx.le, Or.inl (Real.sqrt_pos.2 hx).ne'⟩, realEllipticDomain_of_lt_one (by simpa only [div_eq_mul_inv, one_mul] using hm) _⟩
  · rw [hA t]
    simpa only [div_eq_mul_inv, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_two_real] using d

/-- At `a = b = 1`, the corrected formula includes the original counterexample `x = 0`. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent env 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent, Condition.Holds, Defined, eval]
  · have h6 : intValue? (6 : ℝ) = some 6 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    refine .of_forall fun x => ?_
    have h : 0 < (1 : ℝ) + x ^ 6 := by positivity
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedFormRealArctangent,
      rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.real,
      h6, intValue?_two_real, intValue?_neg_one_real, h.le, (Real.sqrt_pos.2 h).ne']

end OSR.Rubi
