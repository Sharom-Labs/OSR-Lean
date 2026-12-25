module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MiscellaneousHyperbolic
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section06_07_06.mem_slitPlane_of_eventually_mem_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9817
  description := "RUBI 6.7.6 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:18" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.conditions rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.body rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.result rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, hkn, hm1, h2] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : FieldInterpretation.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "n") (.int (-1))) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  try simp only [hem, hen, Int.cast_eq_zero, ne_eq] at hc2 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hen, hsn1, hsn2, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hwn00, hwn01, hwn02, hwn03, hwn10, hwn11, hwn12, hwn13, hwn20, hwn21, hwn22, hwn23, hwn30, hwn31, hwn32, hwn33, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqnm30 : (kn : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm31 : -3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm21 : -2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnm11 : -1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp11 : 1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp21 : 2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try have hqnp31 : 3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    try rw [show (kn + -2 + 2 : ℤ) = kn by ring]
    try rw [show (kn + -1 + 1 : ℤ) = kn by ring]
    try rw [show (kn + 1 + -1 : ℤ) = kn by ring]
    try rw [show (kn + 2 + -2 : ℤ) = kn by ring]
    try rw [show (-2 + (kn + 2) : ℤ) = kn by ring]
    try rw [show (-1 + (kn + 1) : ℤ) = kn by ring]
    try rw [show (1 + (kn + -1) : ℤ) = kn by ring]
    try rw [show (2 + (kn + -2) : ℤ) = kn by ring]
    try rw [show (1 + kn : ℤ) = kn + 1 by ring]
    try rw [show (kn + -1 + 2 : ℤ) = kn + 1 by ring]
    try rw [show (kn + 2 + -1 : ℤ) = kn + 1 by ring]
    try rw [show (-1 + (kn + 2) : ℤ) = kn + 1 by ring]
    try rw [show (2 + (kn + -1) : ℤ) = kn + 1 by ring]
    first
    | (have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -1) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((env "e" + (env "f" * t))) 0 with hb1 | hb1
       on_goal 2 =>
         first
         | (simp only [hb1, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inl hb1)
    try rw [show (env "e" + (env "f" * t)) ^ (km) = (env "e" + (env "f" * t)) ^ (km + -1) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (km + -1) 1 hz1
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km + -1) with hP1
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9820
  description := "RUBI 6.7.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#20"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_complex_integer_exponents : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.conditions rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.body rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.result rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, hkn, hm1, h2] at h0
  have hen : env "n" = (kn : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : FieldInterpretation.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : FieldInterpretation.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : FieldInterpretation.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : FieldInterpretation.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "n") (.int (-1))) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  try simp only [hem, hen, Int.cast_eq_zero, ne_eq] at hc2 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hc3, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, hen, hsn1, hsn2, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hwn00, hwn01, hwn02, hwn03, hwn10, hwn11, hwn12, hwn13, hwn20, hwn21, hwn22, hwn23, hwn30, hwn31, hwn32, hwn33, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqnm30 : (kn : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm31 : -3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm21 : -2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnm11 : -1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp11 : 1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp21 : 2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try have hqnp31 : 3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    try rw [show (kn + -2 + 2 : ℤ) = kn by ring]
    try rw [show (kn + -1 + 1 : ℤ) = kn by ring]
    try rw [show (kn + 1 + -1 : ℤ) = kn by ring]
    try rw [show (kn + 2 + -2 : ℤ) = kn by ring]
    try rw [show (-2 + (kn + 2) : ℤ) = kn by ring]
    try rw [show (-1 + (kn + 1) : ℤ) = kn by ring]
    try rw [show (1 + (kn + -1) : ℤ) = kn by ring]
    try rw [show (2 + (kn + -2) : ℤ) = kn by ring]
    try rw [show (1 + kn : ℤ) = kn + 1 by ring]
    try rw [show (kn + -1 + 2 : ℤ) = kn + 1 by ring]
    try rw [show (kn + 2 + -1 : ℤ) = kn + 1 by ring]
    try rw [show (-1 + (kn + 2) : ℤ) = kn + 1 by ring]
    try rw [show (2 + (kn + -1) : ℤ) = kn + 1 by ring]
    first
    | (have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -1) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((env "e" + (env "f" * t))) 0 with hb1 | hb1
       on_goal 2 =>
         first
         | (simp only [hb1, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inl hb1)
    try rw [show (env "e" + (env "f" * t)) ^ (km) = (env "e" + (env "f" * t)) ^ (km + -1) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (km + -1) 1 hz1
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km + -1) with hP1
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

def Section06_07_06.derivativeValueOfHasDerivAt {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.result) (rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.body) :
      (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .tanh (env "c"+env "d"*v))) ≠ 0) := by
    trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .tanh (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (env "a"+env "b"*(FieldInterpretation.real.fn .tanh (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_tanh _).comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    have dv := hasDerivAt_real_zpow_comp ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := (du.mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.derivativeValueOfHasDerivAt dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9818
  description := "RUBI 6.7.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#19"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.result) (rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.body) :
      (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .coth (env "c"+env "d"*v))) ≠ 0) ∧ Real.sinh (env "c"+env "d"*v) ≠ 0 := by
    change (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .coth (env "c"+env "d"*v))) ≠ 0) ∧ FieldInterpretation.real.fnDefined .csch (env "c"+env "d"*v)
    trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "c"+env "d"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .coth (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (env "a"+env "b"*(FieldInterpretation.real.fn .coth (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_coth pole).comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    have dv := hasDerivAt_real_zpow_comp ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.derivativeValueOfHasDerivAt dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.result) (rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.body) :
      (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .sech (env "c"+env "d"*v))) ≠ 0) := by
    trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .sech (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (env "a"+env "b"*(FieldInterpretation.real.fn .sech (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_sech _).comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    have dv := hasDerivAt_real_zpow_comp ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.derivativeValueOfHasDerivAt dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9821
  description := "RUBI 6.7.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:21" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#21"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result) (rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body) :
      (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ Real.sinh (env "c"+env "d"*v) ≠ 0 := by
    change (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ FieldInterpretation.real.fnDefined .csch (env "c"+env "d"*v)
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "c"+env "d"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_csch pole).comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    have dv := hasDerivAt_real_zpow_comp ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.derivativeValueOfHasDerivAt dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.6 #18: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.conditions
      rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.body rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.result
      rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.tanh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.tanh (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_tanh_of_cosh_ne_zero fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.tanh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.tanh (c + d * t)) n * (a + b * I.fn UnaryOperation.tanh (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t) * (I.fn UnaryOperation.cosh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t) * (I.fn UnaryOperation.cosh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sh1 * ch1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_real : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_complex : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.conditions
      rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.body rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.result
      rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.coth (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.coth (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_coth_of_sinh_ne_zero fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.coth (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.coth (c + d * t)) n * (a + b * I.fn UnaryOperation.coth (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t) * (I.fn UnaryOperation.sinh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t) * (I.fn UnaryOperation.sinh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (ch1 * sh1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_real : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_complex : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #20: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.conditions
      rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.body rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.result
      rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := fc.sech_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.sech (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.sech (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.sech (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.sech (c + d * t)) n * (a + b * I.fn UnaryOperation.sech (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_real : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_complex : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.conditions
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := fc.csch_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csch (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csch (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csch (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.csch (c + d * t)) n * (a + b * I.fn UnaryOperation.csch (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_complex : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy_holds_complex_integer_exponents : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy_holds_complex : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy_holds_real : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy_holds_real_integer_exponents : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction_holds_complex : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction, rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction_holds_real : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction, rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction_holds_real_integer_exponents : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction, rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction_holds_complex_integer_exponents : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction_holds_complex : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction_holds_real : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction_holds_real_integer_exponents : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_complex : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_real : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_real_integer_exponents : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real_integer_exponents
