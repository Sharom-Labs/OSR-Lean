module

public import OSR.Toolkit.Sine
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Section 4.1.5: an expansion into three integrals, and the identity `sin² + cos² = 1` divided by `a² + b²`. -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem Section04_01_05.three_integral_expansion_holds {cs : List Condition} (F H J K A B C : Expr)
    (a : "x" ∉ A.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ A.varList)
    (b : "x" ∉ B.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ B.varList)
    (c : "x" ∉ C.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ C.varList)
    (step : ∀ env : String → 𝕜, (∀ g ∈ cs, g.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F → Defined I env A ∧ Defined I env B ∧ Defined I env C ∧
        Defined I (Function.update env "x" w) H ∧ Defined I (Function.update env "x" w) J ∧ Defined I (Function.update env "x" w) K ∧
        eval I (Function.update env "x" w) F = eval I env A * eval I (Function.update env "x" w) H + eval I env B * eval I (Function.update env "x" w) J + eval I env C * eval I (Function.update env "x" w) K) :
    ReductionHolds I "x" cs F
      (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression A (.var "osrIntegral1")) (Toolkit.productExpression B (.var "osrIntegral2")))
        (Toolkit.productExpression C (.var "osrIntegral3")))
      [("osrIntegral1",H),("osrIntegral2",J),("osrIntegral3",K)] := by
  intro env guards t source
  obtain ⟨da, db, dc, _, _, _, eqn⟩ := step env guards t source.self_of_nhds
  constructor
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun w h => (step env guards w h).2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.2.1
  · intro Φ hp
    have d1 := hp ("osrIntegral1",H) (by simp)
    have d2 := hp ("osrIntegral2",J) (by simp)
    have d3 := hp ("osrIntegral3",K) (by simp)
    constructor
    · filter_upwards with w
      change Defined I (assignmentWithIntegralValues env Toolkit.threeIntegralNames Φ "x" w) _
      simp [Toolkit.sumExpression, Toolkit.productExpression, Defined, (Toolkit.eval_assignmentWithIntegralValues_of_constant a.1 a.2 env Φ w).2,
        (Toolkit.eval_assignmentWithIntegralValues_of_constant b.1 b.2 env Φ w).2, (Toolkit.eval_assignmentWithIntegralValues_of_constant c.1 c.2 env Φ w).2, da, db, dc]
    · rw [eqn]
      have h := ((d1.const_mul (eval I env A)).add (d2.const_mul (eval I env B))).add
        (d3.const_mul (eval I env C))
      apply h.congr_of_eventuallyEq
      filter_upwards with w
      change eval I (assignmentWithIntegralValues env Toolkit.threeIntegralNames Φ "x" w) _ = _
      simp only [Toolkit.sumExpression, Toolkit.productExpression, eval, (Toolkit.eval_assignmentWithIntegralValues_of_constant a.1 a.2 env Φ w).1,
        (Toolkit.eval_assignmentWithIntegralValues_of_constant b.1 b.2 env Φ w).1, (Toolkit.eval_assignmentWithIntegralValues_of_constant c.1 c.2 env Φ w).1,
        Pi.add_apply]
      simp [Toolkit.threeIntegralNames, assignmentWithIntegralValues]

def Section04_01_05.leftOperandOrSelf : Expr → Expr | .app2 _ a _ => a | x => x

def Section04_01_05.rightOperandOrSelf : Expr → Expr | .app2 _ _ b => b | x => x

theorem Section04_01_05.sine_cosine_power_split_identity (a b co si M N Q : ℝ) (circle : si^2+co^2=1)
    (den : a^2+b^2 ≠ 0) :
    (M*co)*(N*si)*Q = b*(a^2+b^2)⁻¹*((M*co)*N*(Q*(a*co+b*si))) +
      a*(a^2+b^2)⁻¹*(M*(N*si)*(Q*(a*co+b*si))) +
      (-(a*b)*(a^2+b^2)⁻¹)*(M*N*Q) := by
  field_simp
  linear_combination -a*b*M*N*Q*circle

end

end OSR.Rubi
