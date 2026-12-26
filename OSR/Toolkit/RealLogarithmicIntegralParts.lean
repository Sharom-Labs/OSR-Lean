module

public import OSR.FractionalPower.Functions
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Integrate a scaled head times `1/x` using `log |x|` -/

namespace OSR.Toolkit.RealLogarithmicIntegralParts
open OSR OSR.Calculus OSR.FractionalPower Filter
open scoped Topology

def x := Expr.var "x"
def z := Expr.app2 .mul (.var "b") x
def logAbs := Expr.app1 .ln (.app1 .abs x)
def mul := Expr.app2 .mul

def chart (r : CalculusRule) (s : OpenMathSymbol) (kernel : Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    result := .app2 .sub (mul (.head s (.args [z])) logAbs) (.var "I1")
    integrals := [("I1", mul kernel logAbs)]
    offCutComplex := []
    description := "Integrate by parts on both real half-lines using log |x|"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

theorem holds (E : HeadInterpretation ℝ) {r : CalculusRule} {s : OpenMathSymbol} {kernel : Expr}
    (hx : r.x = "x")
    (hbody : r.body = mul (.head s (.args [z])) (.pow x (.int (-1))))
    {G : ℝ → ℝ} {D : ℝ → Prop} (hG : ∀ w, E.head s [w] = G w)
    (hD : ∀ w, E.headDefined s [w] ↔ D w)
    (hK : ∀ env t, D (env "b" * t) → t ≠ 0 →
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" t) kernel ∧
      HasDerivAt (fun v => G (env "b" * v))
        (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" t) kernel) t) :
    (chart r s kernel).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r s kernel).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx, hbody]
  intro env _ t hF
  simp [mul, logAbs, z, x, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    intValue_real_neg_one, Real.rpow_neg_one, negative_one, abs_pos, Real.log_abs, hG, hD, -eventually_and] at hF ⊢
  refine ⟨hF.mono (fun v hv => ⟨(hK env v hv.1 hv.2).1, hv.2⟩), fun Φ hI => ⟨?_, ?_⟩⟩
  · exact hF
  · have ht := hF.self_of_nhds
    have hg := (hK env t ht.1 ht.2).2
    refine ((hg.fun_mul (Real.hasDerivAt_log ht.2)).fun_sub hI).congr_deriv ?_
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    ring

end OSR.Toolkit.RealLogarithmicIntegralParts
