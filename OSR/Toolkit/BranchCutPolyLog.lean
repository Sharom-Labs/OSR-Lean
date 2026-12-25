module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PolyLog

@[expose] public section
noncomputable section

/-! Polylogarithms off the branch cut of the logarithm. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {E : HeadInterpretation ℂ}
variable {env : String → ℂ}
variable {x : String} {cs : List Condition} {F G : Expr} {es : List Expr}
  {ints : List (String × Expr)}

theorem PolyLogDerivativeLaws.complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.polyLog]) :
    PolyLogDerivativeLaws (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane :=
  let L := complex hE
  ⟨L.head, L.dom, L.deriv, L.zero, L.one⟩

/-- `PolyLog[s, 1 - z]` is off its cut where `ln(z)` is. -/
theorem one_sub_mem_polyLogPlane {E : HeadInterpretation ℂ} (z : ℂ) (h : (complexAwayFromLogCut E).lnDefined z) :
    1 - z ∈ Heads.polyLogPlane := by
  have h : z ∈ Complex.slitPlane := h
  rcases Complex.mem_slitPlane_iff.1 h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

end

section
open Filter Topology
open OSR.FractionalPower OSR.Calculus

/-- What the rules for `PolyLog[2, 1 - u]` ask of `ln`. -/
theorem hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane {E : HeadInterpretation ℂ} (z : ℂ) (h : (complexAwayFromLogCut E).lnDefined z) :
    z ≠ 0 ∧ 1 - z ∈ Heads.polyLogPlane ∧ HasDerivAt (complexAwayFromLogCut E).ln z⁻¹ z :=
  ⟨Complex.slitPlane_ne_zero h, one_sub_mem_polyLogPlane z h, (LogDerivativeLaws.complex_away_from_log_cut E).ln z h⟩

end

end OSR.Toolkit
