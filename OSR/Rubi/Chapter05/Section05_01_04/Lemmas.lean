module

public import OSR.Toolkit.InverseSine
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 5.1.4: a sample point -/

namespace OSR.Rubi.Section05_01_04

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none
open OSR.Toolkit OSR OSR.Calculus Filter Topology

theorem rule_applies_near_half {r : CalculusRule} {ρ : String → ℝ} (h : RealRuleAppliesOnUnitInterval r ρ) :
    (∀ c ∈ r.conditions, c.Holds FieldInterpretation.real ρ) ∧
    ∀ᶠ t in 𝓝 (1 / 2 : ℝ), Defined FieldInterpretation.real (Function.update ρ "x" t) r.body := by
  refine ⟨h.1,?_⟩
  filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)] with t ht
  exact h.2 t ht

end

end OSR.Rubi.Section05_01_04
