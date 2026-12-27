module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRule035
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticOctic

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

def octicAlphaExpr : Expr := .app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.int 2) (.int (-1))))) (.pow (.int 2) (.int (-1)))
def octicBetaExpr : Expr := .app2 .mul (.app2 .sub (.int 1) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.int 2) (.int (-1))))) (.pow (.int 2) (.int (-1)))
def octicScaleExpr : Expr := .app2 .root (.app2 .root (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 2)) (.int 2)
def octicQExpr : Expr := .app2 .mul (.int 2) (.app2 .root octicAlphaExpr (.int 2))
def octicYExpr : Expr := .app2 .mul octicScaleExpr (.var "x")
def octicAExpr : Expr := .app2 .sub (.int 1) (.pow octicYExpr (.int 2))
def octicNExpr : Expr := .app2 .mul octicQExpr octicYExpr
def octicTExpr : Expr := .app2 .root (.app2 .add (.pow octicAExpr (.int 2)) (.pow octicNExpr (.int 2))) (.int 2)

/-- An octic form valid at every real point, for arbitrary real weights if `a,b > 0`. -/
def rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles : CalculusRule :=
  { rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm with
    id := "integration.rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles"
    conditions := [.gt (.var "a") (.int 0), .gt (.var "b") (.int 0)]
    result := .app2 .mul
      (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) octicQExpr) octicScaleExpr)
        (.app2 .root (.var "a") (.int 2))) (.int (-1)))
      (.app2 .add
        (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow octicScaleExpr (.int 2)) (.int (-1)))))
          (.head ⟨"rubi1", "EllipticF"⟩ (.args
            [.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul octicNExpr (.pow (.app2 .add octicTExpr octicAExpr) (.int (-1))))),
              .app2 .mul (.app2 .sub octicAlphaExpr octicBetaExpr) (.pow octicAlphaExpr (.int (-1)))])))
        (.app2 .mul (.app2 .sub (.var "c") (.app2 .mul (.var "d") (.pow (.pow octicScaleExpr (.int 2)) (.int (-1)))))
          (.head ⟨"rubi1", "EllipticF"⟩ (.args
            [.app1 .arcsin (.app2 .mul octicNExpr (.pow (.app2 .add (.int 1) (.pow octicYExpr (.int 2))) (.int (-1)))),
              .app2 .mul octicBetaExpr (.pow octicAlphaExpr (.int (-1)))])))) }

def rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles.heads : List HeadSemantics := [ellipticF]

theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles.heads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hc t _ => ?_⟩
  have H := EllipticFHeadHasItsMeaning.real hE
  have K := PowerDerivativeLaws.realWithHeads E
  have p8 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 8 = u ^ 8 := by simpa using K.pow_int u 8
  simp only [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, octicAlphaExpr, octicBetaExpr, octicScaleExpr, octicQExpr, octicYExpr,
    octicAExpr, octicNExpr, octicTExpr, H.val, H.dom, Function.update_self, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, K.pow_neg_one, K.pow_two, p8, Int.cast_ofNat, Int.cast_one,
    Int.cast_neg, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    one_mul, and_true, true_and] at hc ⊢
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨ha, hb⟩ := hc
  let k := √(√(√(b * a⁻¹)))
  have hba : 0 < b * a⁻¹ := mul_pos hb (inv_pos.2 ha)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkb : a * k ^ 8 = b := by
    dsimp only [k]
    rw [show 8 = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by positivity), show 4 = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hba.le]
    field_simp
  have dr := hasDerivAt_elliptic_octic_weighted_real (c := c) (d := d) (t := t) ha hk hkb
  constructor
  · refine .of_forall fun x => ?_
    obtain ⟨hβ, hβα, hα, h₁, h₂⟩ := octic_parameters
    have ha₀ := Real.sqrt_pos.2 ha
    have ha₁ := ha.ne'
    have hq : 0 < 2 * √octicAlpha := by have := hβ.trans hβα; positivity
    have hm₁ : (octicAlpha - octicBeta) / octicAlpha < 1 :=
      (div_lt_one (hβ.trans hβα)).2 (sub_lt_self _ hβ)
    have hm₂ : octicBeta / octicAlpha < 1 := (div_lt_one (hβ.trans hβα)).2 hβα
    have hφ := (octic_half_angle_pos (hβ.trans hβα) (k * x)).2
    have hψ := (hasDerivAt_elliptic_octic_sub_real (t := k * x) hα hβ hβα h₁ h₂).1
    simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
      intValue?_neg_one_real, Expr.closed, Option.some.injEq, exists_eq_left', Int.reduceLT, Bool.true_eq,
      and_true, true_and, false_implies, true_implies, true_or]
    have haExpr : (1 + √2 * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ = octicAlpha := by unfold octicAlpha; ring
    have hbExpr : (1 - √2 * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ = octicBeta := by unfold octicBeta; ring
    simp only [haExpr, hbExpr, show √√√(b * a⁻¹) = k from rfl]
    simp only [div_eq_mul_inv] at hm₁ hm₂ hψ
    have had := (abs_lt.1 hψ).1.le
    have hau := (abs_lt.1 hψ).2.le
    have haPos := hβ.trans hβα
    repeat' apply And.intro
    all_goals first
      | exact realEllipticDomain_of_lt_one hm₁ _
      | exact realEllipticDomain_of_lt_one hm₂ _
      | exact had
      | exact hau
      | positivity
      | (apply Or.inl; first | exact hφ.ne' | positivity)
  · simpa only [octicAlpha, octicBeta, div_eq_mul_inv, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_two_real, one_mul] using dr

/-- The former singular point is admissible. -/
theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles env 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · have h8 : intValue? (8 : ℝ) = some 8 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
    refine .of_forall fun x => ?_
    have h : 0 < (1 : ℝ) + x ^ 8 := by positivity
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedFormRealAngles, rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, Defined, eval, FieldInterpretation.real, h8,
      intValue?_two_real, intValue?_neg_one_real, h.le, (Real.sqrt_pos.2 h).ne']

end OSR.Rubi
