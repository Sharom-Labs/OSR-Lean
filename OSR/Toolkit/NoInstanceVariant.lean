module

public import OSR.Toolkit.NoInstance

@[expose] public section

/-! # Variants of rules with no instance

A variant with more conditions than a rule with no instance over ℝ has none either. -/

namespace OSR.Calculus

variable {hs : List HeadSemantics} {r r' : CalculusRule}

theorem CalculusRule.NoRealInstance.of_conditions_subset (h : r.NoRealInstance hs) (hx : r'.x = r.x)
    (hb : r'.body = r.body) (hc : r.conditions ⊆ r'.conditions) : r'.NoRealInstance hs := by
  intro E hE
  rw [hx, hb]
  exact ⟨fun env h' => (h E hE).1 env fun c hm => h' c (hc hm),
    fun env h' => (h E hE).2 env fun c hm => h' c (hc hm)⟩

end OSR.Calculus
