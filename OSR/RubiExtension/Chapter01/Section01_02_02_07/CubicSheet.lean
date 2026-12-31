module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalWeight
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # A cubic sheet based at a regular point

Normalize the radicand to `1` at the base point and carry the source's
actual signed sheet as a constant. Even over ℂ, the unnormalized cubic
value need not be on the principal square-root chart.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable section

def basedSheet (I : FieldInterpretation K) (F : K → K) (u σ v : K) : K :=
  σ * I.root (F v / F u) 2

omit [CharZero K] in
theorem basedSheet_at {F : K → K} {u σ : K} (hf : F u ≠ 0) (h₁ : I.root 1 2 = 1) :
    basedSheet I F u σ u = σ := by rw [basedSheet, div_self hf, h₁, mul_one]

theorem basedSheet_germ (L : InterpretationLaws I P) {F : K → K} {u σ S : K}
    (hF : HasDerivAt F S u) (hσ : σ ≠ 0) (hs : σ ^ 2 = F u)
    (h₀ : I.rootDefined 1 2) (h₁ : I.root 1 2 = 1) :
    HasDerivAt (basedSheet I F u σ) (S / (2 * σ)) u ∧
    (fun v => basedSheet I F u σ v ^ 2) =ᶠ[𝓝 u] F := by
  have hfu : F u ≠ 0 := hs ▸ pow_ne_zero 2 hσ
  have hval : F u / F u = 1 := div_self hfu
  have hR := L.hasDerivAt_root_comp (hF.div_const (F u))
    (show I.rootDefined (F u / F u) 2 by rwa [hval]) (by rw [hval]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · refine (hR.1.const_mul σ).congr_deriv ?_
    rw [hval, h₁, inv_one, mul_one, ← hs]
    field_simp
  · filter_upwards [hR.2] with v hv
    change (σ * I.root (F v / F u) 2) ^ 2 = F v
    rw [mul_pow, L.root_sq _ hv, hs, mul_div_cancel₀ _ hfu]

theorem real_root_one_chart :
    FieldInterpretation.real.rootDefined 1 2 ∧ FieldInterpretation.real.root 1 2 = 1 := by
  refine ⟨(InterpretationLaws.real.root_of_pos (u := 1) (show (0 : ℝ) < 1 from zero_lt_one)).1, ?_⟩
  exact Real.sqrt_one

theorem complex_root_one_chart :
    FieldInterpretation.complex.rootDefined 1 2 ∧ FieldInterpretation.complex.root 1 2 = 1 := by
  refine ⟨?_, ?_⟩
  · exact ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), Or.inl (Or.inl (by norm_num))⟩
  · exact Complex.one_cpow _

end
end OSR.RubiExtension.QuarticQuotients
