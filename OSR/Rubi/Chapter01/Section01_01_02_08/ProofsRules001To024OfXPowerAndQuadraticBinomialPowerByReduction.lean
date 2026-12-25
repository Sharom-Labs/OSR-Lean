module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To126
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
    · have h := ((h1.const_mul (env "c")).add (h2.const_mul (env "d")))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        field_simp [*]

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.Holds .real := rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem Section01_01_02_08.hasDerivAt_linear_mul_quadratic_power_div_sq_reduction (a b c d t : ℝ) (j : ℤ) (pos : 0<j) (ht : t≠0)
    (F : ℝ → ℝ) (s : HasDerivAt F ((a*d+2*b*c*(j:ℝ)*t)*(a+b*t^2)^(j-1)*t⁻¹) t) :
    HasDerivAt (fun z => (-1)*(2*c*(j:ℝ)+(-1)*d*z)*(a+b*z^2)^j*(2*(j:ℝ)*z)⁻¹ + F z)
      ((c+d*t)*(a+b*t^2)^j*(t^2)⁻¹) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.hasDerivAt_quadratic_binomial a b t)
  have L := (((hasDerivAt_id' t).const_mul ((-1)*d)).const_add (2*c*(j:ℝ))).const_mul (-1)
  have jp : 0<(j:ℝ) := by exact_mod_cast pos
  have nz : 2*(j:ℝ)*t≠0 := mul_ne_zero (by positivity) ht
  have invD := ((hasDerivAt_id' t).const_mul (2*(j:ℝ))).inv nz
  apply ((((L.mul P).mul invD).add s)).congr_deriv
  reduceSlope [one_mul,mul_one]
  rw [Toolkit.zpow_eq_zpow_sub_one_mul (a+b*t^2) j pos]
  field_simp [ht,jp.ne']
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_real_integer_exponents : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp] at st
  have pj := (intValue?_eq_some_iff _ _).1 hp
  have pos := gs rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq_some_iff ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have jnz := pos.ne'
  constructor
  · intro i hi
    have eq : i = ("I1",rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,jnz] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,jnz] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,jnz] at hv ⊢
      grind
    · project [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,jnz] at st ⊢
      have der := Section01_01_02_08.hasDerivAt_linear_mul_quadratic_power_div_sq_reduction (env "a") (env "b") (env "c") (env "d") t j jp st (Φ "I1") (by simpa [pj] using sl)
      simpa [pj] using der

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section01_01_02_08.mem_slitPlane_of_eventually_mem_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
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

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_complex_integer_exponents : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.conditions rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.body rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.result rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.integrals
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
  refine one_integral_reduction_holds_on_open DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "p")) (.var "x")) (.int (-1)))) (rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.integrals.head!.2) (by decide) ?_
  intro env hcs t hF
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : FieldInterpretation.complex.toInt? (-(kp : ℂ) - 1) = some (-kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : FieldInterpretation.complex.toInt? (-(kp : ℂ) + 1) = some (-kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : FieldInterpretation.complex.toInt? (-(kp : ℂ) - 2) = some (-kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : FieldInterpretation.complex.toInt? (-(kp : ℂ) + 2) = some (-kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : FieldInterpretation.complex.toInt? (-(kp : ℂ) - 3) = some (-kp - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : FieldInterpretation.complex.toInt? (-(kp : ℂ) + 3) = some (-kp + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (kp : ℂ)) = some (2 * kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) * 2) = some (kp * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (kp : ℂ)) = some (3 * kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) * 3) = some (kp * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (kp : ℂ)) = some (4 * kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) * 4) = some (kp * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : FieldInterpretation.complex.toInt? (-(kp : ℂ)) = some (-kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int (0))) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hep, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hkp, hkpp1, hkpp2, hkpm1, hkpm2, hep, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hkp, hkpp1, hkpp2, hkpm1, hkpm2, hep, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hkp, hkpp1, hkpp2, hkpm1, hkpm2, hep, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hkp, hkpp1, hkpp2, hkpm1, hkpm2, hep, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hkp, hkpp1, hkpp2, hkpm1, hkpm2, hep, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hep, hsp1, hsp2, hmlp2, hmlp3, hmlp4, hmrp2, hmrp3, hmrp4, hneg0p, hnegp1, hnegp2, hnegp3, hnegpp1, hnegpp2, hnegpp3, hwp00, hwp01, hwp02, hwp03, hwp10, hwp11, hwp12, hwp13, hwp20, hwp21, hwp22, hwp23, hwp30, hwp31, hwp32, hwp33, hop1, hqp1, hop2, hqp2, hop3, hqp3, hop4, hqp4, FieldInterpretation.toInt?_cast]
    try have hqpm30 : (kp : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm31 : -3 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm21 : -2 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpm11 : -1 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp11 : 1 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp21 : 2 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    try have hqpp31 : 3 + (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    try rw [show (-1 + kp : ℤ) = kp + -1 by ring]
    try rw [show (kp - 1 : ℤ) = kp + -1 by ring]
    try rw [show (-1 + kp : ℤ) = kp + -1 by ring]
    try rw [show (kp + -2 + 1 : ℤ) = kp + -1 by ring]
    try rw [show (kp + 1 + -2 : ℤ) = kp + -1 by ring]
    try rw [show (-2 + (kp + 1) : ℤ) = kp + -1 by ring]
    try rw [show (1 + (kp + -2) : ℤ) = kp + -1 by ring]
    try rw [show (kp + -2 + 2 : ℤ) = kp by ring]
    try rw [show (kp + -1 + 1 : ℤ) = kp by ring]
    try rw [show (kp + 1 + -1 : ℤ) = kp by ring]
    try rw [show (kp + 2 + -2 : ℤ) = kp by ring]
    try rw [show (-2 + (kp + 2) : ℤ) = kp by ring]
    try rw [show (-1 + (kp + 1) : ℤ) = kp by ring]
    try rw [show (1 + (kp + -1) : ℤ) = kp by ring]
    try rw [show (2 + (kp + -2) : ℤ) = kp by ring]
    first
    | (have hz0 : (env "a" + (env "b" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp + -1 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (kp + -1) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((env "a" + (env "b" * (t ^ 2)))) 0 with hb0 | hb0
       on_goal 2 =>
         first
         | (simp only [hb0, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz0 : (env "a" + (env "b" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp + -1 := Or.inl hb0)
    try rw [show (env "a" + (env "b" * (t ^ 2))) ^ (kp) = (env "a" + (env "b" * (t ^ 2))) ^ (kp + -1) * (env "a" + (env "b" * (t ^ 2))) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_division_ring ((env "a" + (env "b" * (t ^ 2)))) (kp + -1) 1 hz0
      rwa [show kp + -1 + ((1 : ℕ) : ℤ) = kp by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * (t ^ 2))) ^ (kp + -1) with hP0
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #78: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #79: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.body rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.result
      rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.2.8 #91: lowering `p` by 1. -/
theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (op : PositiveAddOneNonzeroLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.conditions
      rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.body rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.result
      rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hi1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction_holds_real : rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PositiveAddOneNonzeroLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction_holds_complex : rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex
    StrictOrderLaws.complex

/-- 1.1.2.8 #92: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hg2 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r90` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "p") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #90: raising `m` by 1. -/
theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, ho2, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r94` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "p") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #94: raising `m` by 1. -/
theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, ho1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Release #21: lowering the exponents of `x` and of `a + b x^2`. -/
theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (irrefl : ¬I.lt 0 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.conditions rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.body
      rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.result rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -⟩ := hcs
  have hp0 : p ≠ 0 := fun h => irrefl (h ▸ hp)
  obtain ⟨hA, hX⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 := hX.mono fun x h h0 => K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by simp [h0])
  have ht := hz.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨⟨hAi, hz.mono fun x h => Or.inl h⟩,
    fun Φ h1 => ⟨⟨hA, hz.mono fun x h => Or.inl ⟨hp0, h⟩⟩, ?_⟩⟩
  have dA : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have dL : HasDerivAt (fun v => d * v + -(2 * c * p)) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).add_const (-(2 * c * p))
  have h := (((dL.mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hA.self_of_nhds dA)).mul
    (hasDerivAt_inv ht)).const_mul (2 * p)⁻¹).add h1
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply, mul_inv]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_real : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    (by simp [FieldInterpretation.real])

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_complex : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    (by simp [FieldInterpretation.complex])

omit [CharZero 𝕜] in
/-- Release #23: the numerator `c + d x` is distributed next to a square root. -/
theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.body
      rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨ht, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hD⟩, hR, hz.mono fun x h => Or.inl h.2⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  field_simp

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, Ho1, Ho2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H6)
      (by ring) (rfl)
  have hz1 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hz2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (e * x) ^ (2 * k1) = (e ^ k1) ^ 2 * (x ^ k1) ^ 2 := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1) ^ 2
      * (x ^ k1) ^ 2)) 1 (2 * k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : e ^ (2 * k1 - 1) = (e ^ k1) ^ 2
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (e * x) ^ (2 * k1 - 1) = (e ^ k1) ^ 2 * e⁻¹ * ((x ^ k1) ^ 2 * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m
      * ((e ^ k1) ^ 2 * e⁻¹ * ((x ^ k1) ^ 2 * x⁻¹))) 1 (2 * k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e * x) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2 * (x ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show e * x = e * x by ring, mul_zpow, hz1, hz2])
  have hp9 := L.pow_eq_of_zpow_eq (v := e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (e ^ k1) ^ 2 * e⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (2 * k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show e * x = e * x by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H7, H8⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize (a + b * x ^ 2) ^ k1 = X3 at *
  generalize b ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + n + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.conditions rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.body rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.result rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : x ^ (k1 + k2 - 1) = x ^ k1 * x ^ k2
      * x⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := x ^ k1 * x ^ k2
      * x⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + k2 - 2) = x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨hp1.1, ⟨hp2.1, hp3.1, hp6.1⟩, hp3.1, hp7.1⟩, H9⟩, ⟨⟨⟨hp3.1, hp4.1⟩,
      mul_ne_zero (H6) (H1)⟩, H6⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize x ^ k2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.conditions rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.body rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.result rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hz2 : c ^ (k1 + k2 - 2) = c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 2) (r := c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹) (k1 + k2 - 2) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 - 1) = d ^ k2
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 1) (r := d ^ k2 * d⁻¹) (k2 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : d ^ (k2 - 2) = d ^ k2
      * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 2) (r := d ^ k2 * (d ^ 2)⁻¹) (k2 - 2) (H2)
      (by push_cast; ring) (hz4)
  have hz5 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜)) (r := d ^ k2) k2 (H2)
      (by ring) (rfl)
  have hz6 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H8 ⊢
  have hn3 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn4 : c + -1 * d * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = (d ^ k2 * b
        * I.root (-(b * c ^ 2) / d ^ 2 + b
        * x ^ 2) 2) / (d) by (generalize d ^ k2 = X7 at *; generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H7)))) (H2)
  have hn6 : b * (d ^ k2 * (d ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (d ^ k2 * (d ^ 2)⁻¹) = (d ^ k2
        * b) / (d ^ 2) by (generalize d ^ k2 = X7 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨⟨hp4.1, hp8.1⟩, ⟨hp9.1, hp1.1⟩, hp10.1⟩,
      hn4⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, hr1⟩, hn5⟩, hp7.1, hn6⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      ?_⟩
  have hx1 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx2 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx3 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize x ^ k2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize c ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule012XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.conditions rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.body rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.result rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hz2 : c ^ (k1 + k2 - 2) = c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 2) (r := c ^ k1 * c ^ k2
      * (c ^ 2)⁻¹) (k1 + k2 - 2) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 - 1) = d ^ k2
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜) + -1 * 1) (r := d ^ k2 * d⁻¹) (k2 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1 * (c + d
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz4)
  have hz5 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H1)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k2 : 𝕜)) (r := (d ^ k2)⁻¹) (-k2) (H2)
      (by push_cast; ring) (hz6)
  have hz7 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H8 ⊢
  have hn3 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn4 : c + -1 * d * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * (d ^ k2 * d⁻¹) * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = (d ^ k2 * b
        * I.root (-(b * c ^ 2) / d ^ 2 + b
        * x ^ 2) 2) / (d) by (generalize d ^ k2 = X7 at *; generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H2)) (H4)) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H7)))) (H2)
  refine ⟨⟨⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨hp7.1, ⟨⟨hp4.1, hp8.1⟩, hp9.1⟩,
      hp10.1⟩, hn4⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, hr1⟩, hn5⟩, H3⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      ?_⟩
  have hx1 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx2 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx3 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx4 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize x ^ k2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize c ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule013XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) + (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 2 0 (by decide) Hg1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b * ((k1 : 𝕜) + 2 * ((k2 : 𝕜) / 2) + 2) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) + 2 * ((k2 : 𝕜) / 2) + 2) = b
        * ((k1 : 𝕜) + (k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨hp5.1, H7⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : (k1 : 𝕜) + 2 * ((k2 : 𝕜) / 2) + 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) ((k2 : 𝕜) / 2) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : (k1 : 𝕜) + 2 * ((k2 : 𝕜) / 2) + 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H11)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H11, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H11)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H10 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H9, hp2.1⟩, ⟨H3, H4⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
