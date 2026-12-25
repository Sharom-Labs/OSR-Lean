module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OSR.Toolkit.Provenance
import OSR.Core.Calculus
import OSR.IntegrationNum1.Provenance
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 3: antiderivatives of `ln` of a linear function -/

namespace OSR.Rubi.S3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem affinePrimitive (f g L t : ℂ) (k : ℤ)
    (base : f+g*t ≠ 0 ∨ 0≤k) (g0 : g≠0) (k0 : (k:ℂ)+1≠0) :
    HasDerivAt (fun z => (f+g*z)^(k+1)*L*(g*((k:ℂ)+1))⁻¹) ((f+g*t)^k*L) t := by
  have within : f+g*t ≠ 0 ∨ 0 ≤ k+1 := base.imp_right (by omega)
  have da : HasDerivAt (fun z => f+g*z) g t := by
    simpa using ((hasDerivAt_id' t).const_mul g).const_add f
  have h := (((hasDerivAt_zpow (k+1) _ within).comp t da).mul_const L).mul_const (g*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one]
  field_simp

end

section
open OSR OSR.Calculus Filter Topology

theorem prim (d u a : ℂ) (k : ℤ) (hd : d ≠ 0) (hk : (k:ℂ)+1 ≠ 0) (base : d*u ≠ 0 ∨ 0 ≤ k+1) :
    HasDerivAt (fun z : ℂ => (d*z)^(k+1)*a*(d*((k:ℂ)+1))⁻¹) ((d*u)^k*a) u := by
  have h := (((hasDerivAt_zpow (k+1) _ base).comp u ((hasDerivAt_id' u).const_mul d)).mul_const a).mul_const (d*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_one]
  field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec106_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec106_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec106_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec111_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec111_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec111_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec112_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec112_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec112_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec97_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec97_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec97_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.S3
