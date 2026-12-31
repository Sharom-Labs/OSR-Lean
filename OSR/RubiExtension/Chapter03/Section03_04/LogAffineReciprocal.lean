module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section

/-! # A negative monomial order with a denominator at the logarithm letter -/

namespace OSR.RubiExtension.Logarithms

theorem raise_affine_reciprocal {K : Type} [NontriviallyNormedField K]
    (d e x : K) (m : ℤ) (L J I : K → K)
    (hd : d ≠ 0) (hx : x ≠ 0) (hq : d+e*x ≠ 0)
    (hJ : HasDerivAt J (x^m*L x) x)
    (hI : HasDerivAt I (x^(m+1)*L x/(d+e*x)) x) :
    HasDerivAt (fun t => (J t-e*I t)/d) (x^m*L x/(d+e*x)) x := by
  apply ((hJ.sub (hI.const_mul e)).div_const d).congr_deriv
  rw [zpow_add₀ hx, zpow_one]
  field_simp [hd, hq]; ring


end OSR.RubiExtension.Logarithms
