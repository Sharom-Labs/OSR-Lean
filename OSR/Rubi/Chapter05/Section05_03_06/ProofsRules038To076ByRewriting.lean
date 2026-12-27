module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ConjugateQuotient
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 5.3.6: exponentials of `arctan(w)` and `arctan(1/w)` for a linear function `w` of `x` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- The equation of the two substitutions, with `A/B = y^(2/(i n))`. -/
private theorem Section05_03_06.exp_arctan_substitution_jacobian_identity {A B T g h e y t b c n : ℂ} (j : ℤ) (hg : g = Complex.I * h) (he : 2 * Complex.I * e = h ^ 2)
    (A0 : A ≠ 0) (B0 : B ≠ 0) (T0 : T ≠ 0) (h0 : h ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (n0 : n ≠ 0) :
    t ^ j * y = 4 * (Complex.I ^ j * n * b ^ (j + 1) * c ^ (j + 1))⁻¹ * (A * B⁻¹ * (g * b * c * t * T) ^ j * ((h * T) ^ (j + 2))⁻¹ *
      (y * (Complex.I * n * 2⁻¹ * (e * (b * c) * T ^ 2 * B * A⁻¹)))) := by
  have e2 : (h * T) ^ (j + 2) = h ^ j * T ^ j * (h ^ 2 * T ^ 2) := by
    rw [zpow_add₀ (mul_ne_zero h0 T0), mul_zpow, zpow_ofNat, mul_pow]
  rw [e2, hg, zpow_add_one₀ b0, zpow_add_one₀ c0]
  simp only [mul_zpow]
  have i1 := zpow_ne_zero j Complex.I_ne_zero
  have i2 := zpow_ne_zero j h0
  have i3 := zpow_ne_zero j T0
  have i4 := zpow_ne_zero j b0
  have i5 := zpow_ne_zero j c0
  generalize Complex.I ^ j = x1, h ^ j = x2, T ^ j = x3, b ^ j = x4, c ^ j = x5, t ^ j = x6 at *
  field_simp
  linear_combination -(2 * x6 * y) * he

/-- A real exponent `i n/2` from -1 to 1. -/
private theorem Section05_03_06.half_I_mul_is_real_and_abs_le_one {n : ℂ} (h1 : FieldInterpretation.complex.lt (-2) (Complex.I * n) ∨ Complex.I * n = -2)
    (h2 : FieldInterpretation.complex.lt (Complex.I * n) 2 ∨ 2 = Complex.I * n) :
    (Complex.I * n * 2⁻¹).im = 0 ∧ |(Complex.I * n * 2⁻¹).re| ≤ 1 := by
  have a : (-2 : ℂ).re ≤ (Complex.I * n).re ∧ (-2 : ℂ).im = (Complex.I * n).im := h1.elim (fun h => ⟨h.2.2.le, h.1.trans h.2.1.symm⟩) fun h => by simp [h]
  have b : (Complex.I * n).re ≤ (2 : ℂ).re ∧ (Complex.I * n).im = (2 : ℂ).im := h2.elim (fun h => ⟨h.2.2.le, h.1.trans h.2.1.symm⟩) fun h => by simp [← h]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e : Complex.I * n * 2⁻¹ = ((2⁻¹ : ℝ) : ℂ) * (Complex.I * n) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  generalize Complex.I * n = q at *
  replace a1 : -2 ≤ q.re := by simpa using a1
  replace b1 : q.re ≤ 2 := by simpa using b1
  replace b2 : q.im = 0 := by simpa using b2
  exact ⟨by rw [b2, mul_zero], abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution.heads rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution.heads) (by simp [rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  refine L.substitution_holds_of_integrand_values fun env hc => ⟨4 * ((powerAwayFromLogCut E).pow Complex.I (env "m") * env "n" * (powerAwayFromLogCut E).pow (env "b") (env "m" + 1) * (powerAwayFromLogCut E).pow (env "c") (env "m" + 1))⁻¹,
    fun v => (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * v)) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + Complex.I * env "c" * (env "a" + env "b" * v)) ^ (Complex.I * env "n" * 2⁻¹))⁻¹, fun v => ?_, fun t hF => ?_⟩
  · read_rule
    simp only [hi, L.pow.pow_neg_one]
    rfl
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩, n0, b0, c0⟩ := hc
  obtain ⟨hm, hs⟩ := ht
  replace hs : 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 ∈ Complex.slitPlane := hs
  have t0 := L.pow.ne_zero _ _ hm
  obtain ⟨q1, q2⟩ := Section05_03_06.half_I_mul_is_real_and_abs_le_one (n := env "n") h1 h2
  have q0 : Complex.I * env "n" * 2⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero n0) (by norm_num)
  have dw : HasStrictDerivAt (fun v => env "a" + env "b" * v) (env "b") t := hasStrictDerivAt_affine _ _ t
  have eA : 1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t) = 1 + -(Complex.I * (env "c" * (env "a" + env "b" * t))) := by ring
  have eB : 1 + Complex.I * env "c" * (env "a" + env "b" * t) = 1 + Complex.I * (env "c" * (env "a" + env "b" * t)) := by ring
  obtain ⟨sA, sB, -, hd⟩ := mem_slitPlane_and_arg_bounds_of_add_eq_two (u := 1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) (v := 1 + Complex.I * env "c" * (env "a" + env "b" * t)) (by rw [eA, eB]; ring) (by
    rw [eA, eB, show (1 + -(Complex.I * (env "c" * (env "a" + env "b" * t)))) * (1 + Complex.I * (env "c" * (env "a" + env "b" * t))) = 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 by
      linear_combination -(env "c" * (env "a" + env "b" * t)) ^ 2 * Complex.I_sq]
    exact hs)
  have A0 := Complex.slitPlane_ne_zero sA
  have B0 := Complex.slitPlane_ne_zero sB
  obtain ⟨ys, ye⟩ := cpow_div_cpow_inv_exponent_eq_div (r := 2 * (Complex.I * env "n")⁻¹) A0 B0 hd q0 q1 q2 (by field_simp)
  replace ye : (powerAwayFromLogCut E).pow ((1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹))⁻¹)
    (2 * (Complex.I * env "n")⁻¹) = _ := ye
  have dA : HasStrictDerivAt (fun v => 1 + -1 * Complex.I * env "c" * (env "a" + env "b" * v)) (-1 * Complex.I * env "c" * env "b") t := by
    refine (((dw.const_mul (-1 * Complex.I * env "c")).const_add 1)).congr_deriv ?_
    ring
  have dB : HasStrictDerivAt (fun v => 1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "c" * env "b") t := by
    refine (((dw.const_mul (Complex.I * env "c")).const_add 1)).congr_deriv ?_
    ring
  have dy := hasStrictDerivAt_quotient_power (q := Complex.I * env "n" * 2⁻¹) dA dB sA sB
  have iA := mul_inv_cancel₀ A0
  have iB := mul_inv_cancel₀ B0
  have T0 : (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ≠ 0 := inv_ne_zero B0
  have eN : 1 + -1 * Complex.I * env "a" * env "c" + -1 * (1 + Complex.I * env "a" * env "c") * ((1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) = 2 * Complex.I * env "b" * env "c" * t * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ := by
    linear_combination -(1 - Complex.I * env "a" * env "c") * iB
  have eS : 1 + ((1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) = 2 * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ := by
    linear_combination -iB
  have eD : (-1 * Complex.I * env "c" * env "b") * (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ - (Complex.I * env "c" * env "b") * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ = -2 * Complex.I * (env "b" * env "c") * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2 * (1 + Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ := by
    linear_combination Complex.I * env "c" * env "b" * ((1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ + 2 * (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) * iB +
      Complex.I * env "c" * env "b" * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ * iA
  have y0 : (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹))⁻¹ ≠ 0 := Complex.slitPlane_ne_zero ys
  rw [eD] at dy
  have I0 := Complex.I_ne_zero
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have N0 : 2 * Complex.I * env "b" * env "c" * t * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I0) b0) c0) t0) T0
  have S0 : (2 : ℂ) * (1 + Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ≠ 0 := mul_ne_zero two T0
  have j1 : (j : ℂ) + 1 = ((j + 1 : ℤ) : ℂ) := by push_cast; rfl
  have j2 : (j : ℂ) + 2 = ((j + 2 : ℤ) : ℂ) := by push_cast; rfl
  have dI := fun k => L.pow.int_defined Complex.I k I0
  have db := fun k => L.pow.int_defined _ k b0
  have dc := fun k => L.pow.int_defined _ k c0
  have yd : ∀ q, (powerAwayFromLogCut E).powDefined ((1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹))⁻¹) q :=
    fun q => .inl ys
  have DA : ∀ q, (powerAwayFromLogCut E).powDefined (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl sA
  have DB : ∀ q, (powerAwayFromLogCut E).powDefined (1 + Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl sB
  have DB0 := fun q => L.pow_ne (DB q)
  have X : (complexAwayFromLogCut E).exp (env "n" * (complexAwayFromLogCut E).arctan (env "c" * (env "a" + env "b" * t))) = (1 + -1 * Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹) *
      ((1 + Complex.I * env "c" * (env "a" + env "b" * t)) ^ (Complex.I * env "n" * 2⁻¹))⁻¹ := by
    rw [eA, eB]
    exact (conjugatePowers_arctan E hs).2 _ _ rfl
  have In0 := mul_ne_zero Complex.I_ne_zero n0
  refine ⟨_, ?_, dy, ?_, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp only [hi', DA, DB, DB0, ne_eq, and_true, true_and, or_true, not_false_eq_true, and_self]
  · refine mul_ne_zero y0 (mul_ne_zero q0 ?_)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I0) (mul_ne_zero b0 c0)) (pow_ne_zero 2 T0)) B0) (inv_ne_zero A0)
  · simp only [ye, eN, eS, hj, j2, hi', yd, In0, N0, S0, L.pow.pow_int, L.pow.int_defined _ _ N0, L.pow.int_defined _ _ S0,
      zpow_ne_zero _ S0, true_and, or_true, not_false_eq_true, and_self]
  · simp only [ye, eN, eS, X, hj, j1, j2, L.pow.pow_int]
    exact Section05_03_06.exp_arctan_substitution_jacobian_identity j (by ring) (by linear_combination -4 * Complex.I_sq) A0 B0 T0 two b0 c0 n0
  · simp only [hj, j1, hi', dI, db, dc, n0, L.pow.pow_int, zpow_ne_zero _ I0, zpow_ne_zero _ b0, zpow_ne_zero _ c0, true_and, or_true,
      not_false_eq_true, and_self, mul_ne_zero_iff, mul_eq_zero, or_self]
  · trivial

private theorem Section05_03_06.mobius_of_inv_linear_numerator_identity {a b c t Q : ℂ} (h0 : Q ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) (h : Q = Complex.I * c * (a + b * t)) :
    1 + Complex.I * a * c + (1 + -1 * Complex.I * a * c) * ((1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹) =
      2 * Complex.I * b * c * t * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ := by
  have e : Q * (1 + -1 * 1 * Q⁻¹) = Q - 1 := by field_simp; ring
  have e1 : (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = (Q + 1) * (Q - 1)⁻¹ := by rw [← e, mul_inv]; field_simp
  have h2 : Q - 1 ≠ 0 := e ▸ mul_ne_zero h0 h1
  rw [e, e1]
  field_simp
  linear_combination 2 * h

private theorem Section05_03_06.mobius_of_inv_sub_one {Q : ℂ} (h0 : Q ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) :
    -1 + (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = 2 * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ := by
  have e : Q * (1 + -1 * 1 * Q⁻¹) = Q - 1 := by field_simp; ring
  have e1 : (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = (Q + 1) * (Q - 1)⁻¹ := by rw [← e, mul_inv]; field_simp
  have h2 : Q - 1 ≠ 0 := e ▸ mul_ne_zero h0 h1
  rw [e, e1]
  field_simp
  ring

private theorem Section05_03_06.mobius_of_inv_derivative_identity {b c Q : ℂ} (ha : 1 + 1 * Q⁻¹ ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) :
    -(Complex.I * c * b) * Q⁻¹ ^ 2 * (1 + 1 * Q⁻¹)⁻¹ - Complex.I * c * b * Q⁻¹ ^ 2 * (1 + -1 * 1 * Q⁻¹)⁻¹ =
      -2 * Complex.I * (b * c) * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ ^ 2 * (1 + -1 * 1 * Q⁻¹) * (1 + 1 * Q⁻¹)⁻¹ := by
  have e : (1 + 1 * Q⁻¹)⁻¹ + (1 + -1 * 1 * Q⁻¹)⁻¹ = 2 * ((1 + 1 * Q⁻¹)⁻¹ * (1 + -1 * 1 * Q⁻¹)⁻¹) := by
    have s : (1 + 1 * Q⁻¹) + (1 + -1 * 1 * Q⁻¹) = 2 := by ring
    rw [← s]
    generalize 1 + 1 * Q⁻¹ = A at *
    generalize 1 + -1 * 1 * Q⁻¹ = B at *
    field_simp
    ring
  have e1 : (1 + -1 * 1 * Q⁻¹)⁻¹ * (1 + -1 * 1 * Q⁻¹) = 1 := inv_mul_cancel₀ h1
  rw [mul_inv]
  generalize (1 + 1 * Q⁻¹)⁻¹ = A at *
  generalize 1 + -1 * 1 * Q⁻¹ = B at *
  linear_combination -(Complex.I * c * b * Q⁻¹ ^ 2) * e + 2 * Complex.I * b * c * Q⁻¹ ^ 2 * A * B⁻¹ * e1

/-- `rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution` with `arctan` for `arctanh` in the integrand. -/
def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected : CalculusRule := {rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution with
  id := rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution.id ++ "Corrected"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  conditions := [.int (.var "m"),
    .ge (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.int (-2)),
    .ge (.int 2) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]}

/-- The heads `rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected.heads rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected.heads) (by simp [rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  refine L.substitution_holds_of_integrand_values fun env hc => ⟨4 * ((powerAwayFromLogCut E).pow Complex.I (env "m") * env "n" * (powerAwayFromLogCut E).pow (env "b") (env "m" + 1) * (powerAwayFromLogCut E).pow (env "c") (env "m" + 1))⁻¹,
    fun v => (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) ^ (Complex.I * env "n" * 2⁻¹))⁻¹, fun v => ?_, fun t hF => ?_⟩
  · read_rule
    simp only [hi, L.pow.pow_neg_one]
    rfl
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionCorrected, rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩, n0, b0, c0⟩ := hc
  obtain ⟨hm, w0, hs⟩ := ht
  replace hs : 1 + ((env "c" * (env "a" + env "b" * t))⁻¹) ^ 2 ∈ Complex.slitPlane := hs
  have t0 := L.pow.ne_zero _ _ hm
  obtain ⟨q1, q2⟩ := Section05_03_06.half_I_mul_is_real_and_abs_le_one (n := env "n") h1 h2
  have q0 : Complex.I * env "n" * 2⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero n0) (by norm_num)
  have Q0 : Complex.I * env "c" * (env "a" + env "b" * t) ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero Complex.I_ne_zero w0
  have e : (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ = -(Complex.I * (env "c" * (env "a" + env "b" * t))⁻¹) := by
    rw [mul_assoc, mul_inv, Complex.inv_I]
    ring
  have dq : HasStrictDerivAt (fun v => Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "c" * env "b") t :=
    (hasStrictDerivAt_affine _ _ t).const_mul _
  have eA : 1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ = 1 + -(Complex.I * ((env "c" * (env "a" + env "b" * t))⁻¹)) := by rw [e]; ring
  have eB : 1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ = 1 + Complex.I * ((env "c" * (env "a" + env "b" * t))⁻¹) := by rw [e]; ring
  obtain ⟨sA, sB, -, hd⟩ := mem_slitPlane_and_arg_bounds_of_add_eq_two (u := 1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) (v := 1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) (by rw [eA, eB]; ring) (by
    rw [eA, eB, show (1 + -(Complex.I * ((env "c" * (env "a" + env "b" * t))⁻¹))) * (1 + Complex.I * ((env "c" * (env "a" + env "b" * t))⁻¹)) = 1 + ((env "c" * (env "a" + env "b" * t))⁻¹) ^ 2 by
      linear_combination -((env "c" * (env "a" + env "b" * t))⁻¹) ^ 2 * Complex.I_sq]
    exact hs)
  have A0 := Complex.slitPlane_ne_zero sA
  have B0 := Complex.slitPlane_ne_zero sB
  obtain ⟨ys, ye⟩ := cpow_div_cpow_inv_exponent_eq_div (r := 2 * (Complex.I * env "n")⁻¹) A0 B0 hd q0 q1 q2 (by field_simp)
  replace ye : (powerAwayFromLogCut E).pow ((1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹))⁻¹)
    (2 * (Complex.I * env "n")⁻¹) = _ := ye
  have dA : HasStrictDerivAt (fun v => 1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (-(Complex.I * env "c" * env "b") * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2) t := by
    refine ((((hasStrictDerivAt_inv Q0).comp t dq).const_mul 1).const_add 1).congr_deriv ?_
    rw [inv_pow]
    ring
  have dB : HasStrictDerivAt (fun v => 1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (Complex.I * env "c" * env "b" * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2) t := by
    refine ((((hasStrictDerivAt_inv Q0).comp t dq).const_mul (-1 * 1)).const_add 1).congr_deriv ?_
    rw [inv_pow]
    ring
  have dy := hasStrictDerivAt_quotient_power (q := Complex.I * env "n" * 2⁻¹) dA dB sA sB
  have iA := mul_inv_cancel₀ A0
  have iB := mul_inv_cancel₀ B0
  have T0 : ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Q0 B0)
  have eN : 1 + Complex.I * env "a" * env "c" + (1 + -1 * Complex.I * env "a" * env "c") * ((1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹)⁻¹) = 2 * Complex.I * env "b" * env "c" * t * ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ := by
    exact Section05_03_06.mobius_of_inv_linear_numerator_identity Q0 B0 rfl
  have eS : -1 + ((1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹)⁻¹) = 2 * ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ := by
    exact Section05_03_06.mobius_of_inv_sub_one Q0 B0
  have eD : (-(Complex.I * env "c" * env "b") * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2) * (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹)⁻¹ - (Complex.I * env "c" * env "b" * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹)⁻¹ = -2 * Complex.I * (env "b" * env "c") * ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ ^ 2 * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) * (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹)⁻¹ := by
    exact Section05_03_06.mobius_of_inv_derivative_identity A0 B0
  have y0 : (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹))⁻¹ ≠ 0 := Complex.slitPlane_ne_zero ys
  rw [eD] at dy
  have I0 := Complex.I_ne_zero
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have N0 : 2 * Complex.I * env "b" * env "c" * t * ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I0) b0) c0) t0) T0
  have S0 : (2 : ℂ) * ((Complex.I * env "c" * (env "a" + env "b" * t)) * (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹))⁻¹ ≠ 0 := mul_ne_zero two T0
  have j1 : (j : ℂ) + 1 = ((j + 1 : ℤ) : ℂ) := by push_cast; rfl
  have j2 : (j : ℂ) + 2 = ((j + 2 : ℤ) : ℂ) := by push_cast; rfl
  have dI := fun k => L.pow.int_defined Complex.I k I0
  have db := fun k => L.pow.int_defined _ k b0
  have dc := fun k => L.pow.int_defined _ k c0
  have yd : ∀ q, (powerAwayFromLogCut E).powDefined ((1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹) * ((1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹))⁻¹) q :=
    fun q => .inl ys
  have DA : ∀ q, (powerAwayFromLogCut E).powDefined (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) q := fun q => .inl sA
  have DB : ∀ q, (powerAwayFromLogCut E).powDefined (1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) q := fun q => .inl sB
  have DB0 := fun q => L.pow_ne (DB q)
  have X : (complexAwayFromLogCut E).exp (env "n" * (complexAwayFromLogCut E).arctan ((env "c" * (env "a" + env "b" * t))⁻¹)) = (1 + 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹) *
      ((1 + -1 * 1 * (Complex.I * env "c" * (env "a" + env "b" * t))⁻¹) ^ (Complex.I * env "n" * 2⁻¹))⁻¹ := by
    rw [eA, eB]
    exact (conjugatePowers_arctan E hs).2 _ _ rfl
  have In0 := mul_ne_zero Complex.I_ne_zero n0
  refine ⟨_, ?_, dy, ?_, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp only [hi', DA, DB, DB0, Q0, ne_eq, and_true, true_and, or_true, not_false_eq_true, and_self]
  · refine mul_ne_zero y0 (mul_ne_zero q0 ?_)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I0) (mul_ne_zero b0 c0)) (pow_ne_zero 2 T0)) B0) (inv_ne_zero A0)
  · simp only [ye, eN, eS, hj, j2, hi', yd, In0, N0, S0, L.pow.pow_int, L.pow.int_defined _ _ N0, L.pow.int_defined _ _ S0,
      zpow_ne_zero _ S0, true_and, or_true, not_false_eq_true, and_self]
  · simp only [ye, eN, eS, X, hj, j1, j2, L.pow.pow_int]
    exact Section05_03_06.exp_arctan_substitution_jacobian_identity j (by ring) (by linear_combination -4 * Complex.I_sq) A0 B0 T0 two b0 c0 n0
  · simp only [hj, j1, hi', dI, db, dc, n0, L.pow.pow_int, zpow_ne_zero _ I0, zpow_ne_zero _ b0, zpow_ne_zero _ c0, true_and, or_true,
      not_false_eq_true, and_self, mul_ne_zero_iff, mul_eq_zero, or_self]
  · trivial

/-- Off the cuts of the arctangent and of `i c (a + b x)`, over ℂ. -/
theorem rubi05_03_06Rule073ExpOfArccotOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads rubi05_03_06Rule073ExpOfArccotOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF =>
      ⟨fun _ => Complex.I * env "c" * env "b", .of_forall fun v => by
        obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads]) hE
        replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
        replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
        simp only [rubi05_03_06Rule073ExpOfArccotOfLinearRewriting] at hc ⊢
        read_rule at hc ⊢
        simp only [hi]
        exact ⟨hi', (hasStrictDerivAt_affine _ _ v).hasDerivAt.const_mul _, mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc.2) hc.1⟩⟩)
    fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule073ExpOfArccotOfLinearRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule073ExpOfArccotOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  simp only [hi] at ht hN ⊢
  have key : ∀ v : ℂ, Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane → 1 + (env "c" * (env "a" + env "b" * v))⁻¹ ^ 2 ∈ Complex.slitPlane →
      1 + Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧ -1 + Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧
      (powerAwayFromLogCut E).pow (Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * (powerAwayFromLogCut E).pow (1 + (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹ = 1 ∧
      (powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹ =
        (complexAwayFromLogCut E).exp (env "n" * (complexAwayFromLogCut E).arctan (env "c" * (env "a" + env "b" * v))⁻¹) := by
    intro v h1 h2
    have e : (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹ = -(Complex.I * (env "c" * (env "a" + env "b" * v))⁻¹) := by
      rw [mul_assoc, mul_inv, Complex.inv_I]
      ring
    have h3 := slitPlane_add_one h1
    have h4 := slitPlane_sub_one h1 (by rw [e, neg_neg]; exact (slitPlane_arctan_factors h2).2)
    obtain ⟨g1, g2⟩ := J.one_add_pow_quotient_identities L (p := Complex.I * env "n" * 2⁻¹) (.inl h1) (.inl h3) (.inl h4)
    refine ⟨h3, h4, g1, g2.trans ?_⟩
    rw [(conjugatePowers_arctan E h2).2 _ _ rfl, e, neg_neg]
  have f1 : ∀ v, 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * v = 1 + Complex.I * env "c" * (env "a" + env "b" * v) := fun v => by ring
  have f2 : ∀ v, -1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * v = -1 + Complex.I * env "c" * (env "a" + env "b" * v) := fun v => by ring
  simp only [f1, f2, one_mul]
  obtain ⟨⟨w0, hA⟩, hz, hs⟩ := ht
  obtain ⟨z1, z2, k1, k2⟩ := key t hz hs
  have D0 : ∀ q, (powerAwayFromLogCut E).powDefined (Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl hz
  have D1 : ∀ q, (powerAwayFromLogCut E).powDefined (1 + Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl z1
  have D2 : ∀ q, (powerAwayFromLogCut E).powDefined (-1 + Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl z2
  refine ⟨fun _ => 0, fun v => (powerAwayFromLogCut E).pow (Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * (powerAwayFromLogCut E).pow (1 + (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (hN.mono fun v hv => (key v hv.1 hv.2).2.2.1), ?_, ?_, ?_⟩
  · simp only [hi', D1, D2, L.pow_ne (D2 _), true_and, or_true, not_false_eq_true, and_self]
  · simp only [hi', D0, D1, (J.add_one L (D0 _) (D1 _)).1, L.pow.ne_zero _ _ (D0 1), L.pow_ne (D1 _), true_and, or_true, not_false_eq_true, and_self,
      forall_const]
  · beta_reduce
    rw [k1, ← k2]
    ring

/-- `rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting` with `arctan` for `arctanh` in the integrand. -/
def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected : CalculusRule := {rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting with
  id := rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting.id ++ "Corrected"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))) (.int 2)))]}

/-- The heads `rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Off the cuts of the arctangent and of `i c (a + b x)`, over ℂ. -/
theorem rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads, Heads.imaginaryUnit])
    (fun E hE => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF =>
      ⟨fun _ => Complex.I * env "c" * env "b", .of_forall fun v => by
        obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads) (by simp [rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads]) hE
        replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
        replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
        simp only [rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected, rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting] at hc ⊢
        read_rule at hc ⊢
        simp only [hi]
        exact ⟨hi', (hasStrictDerivAt_affine _ _ v).hasDerivAt.const_mul _, mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc.2) hc.1⟩⟩)
    fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads) (by simp [rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingCorrected, rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  simp only [hi] at ht hN ⊢
  have key : ∀ v : ℂ, Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane → 1 + (env "c" * (env "a" + env "b" * v))⁻¹ ^ 2 ∈ Complex.slitPlane →
      1 + Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧ -1 + Complex.I * env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧
      (powerAwayFromLogCut E).pow (Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * (powerAwayFromLogCut E).pow (1 + (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹ = 1 ∧
      (powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹ =
        (complexAwayFromLogCut E).exp (env "n" * (complexAwayFromLogCut E).arctan (env "c" * (env "a" + env "b" * v))⁻¹) := by
    intro v h1 h2
    have e : (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹ = -(Complex.I * (env "c" * (env "a" + env "b" * v))⁻¹) := by
      rw [mul_assoc, mul_inv, Complex.inv_I]
      ring
    have h3 := slitPlane_add_one h1
    have h4 := slitPlane_sub_one h1 (by rw [e, neg_neg]; exact (slitPlane_arctan_factors h2).2)
    obtain ⟨g1, g2⟩ := J.one_add_pow_quotient_identities L (p := Complex.I * env "n" * 2⁻¹) (.inl h1) (.inl h3) (.inl h4)
    refine ⟨h3, h4, g1, g2.trans ?_⟩
    rw [(conjugatePowers_arctan E h2).2 _ _ rfl, e, neg_neg]
  have f1 : ∀ v, 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * v = 1 + Complex.I * env "c" * (env "a" + env "b" * v) := fun v => by ring
  have f2 : ∀ v, -1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * v = -1 + Complex.I * env "c" * (env "a" + env "b" * v) := fun v => by ring
  simp only [f1, f2, one_mul]
  obtain ⟨⟨hm, w0, hA⟩, hz, hs⟩ := ht
  obtain ⟨z1, z2, k1, k2⟩ := key t hz hs
  have D0 : ∀ q, (powerAwayFromLogCut E).powDefined (Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl hz
  have D1 : ∀ q, (powerAwayFromLogCut E).powDefined (1 + Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl z1
  have D2 : ∀ q, (powerAwayFromLogCut E).powDefined (-1 + Complex.I * env "c" * (env "a" + env "b" * t)) q := fun q => .inl z2
  refine ⟨fun _ => 0, fun v => (powerAwayFromLogCut E).pow (Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹) * (powerAwayFromLogCut E).pow (1 + (Complex.I * env "c" * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (1 + Complex.I * env "c" * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (hN.mono fun v hv => (key v hv.1 hv.2).2.2.1), ?_, ?_, ?_⟩
  · simp only [hm, hi', D1, D2, L.pow_ne (D2 _), true_and, or_true, not_false_eq_true, and_self]
  · simp only [hi', D0, D1, (J.add_one L (D0 _) (D1 _)).1, L.pow.ne_zero _ _ (D0 1), L.pow_ne (D1 _), true_and, or_true, not_false_eq_true, and_self,
      forall_const]
  · beta_reduce
    rw [k1, ← k2]
    ring

/-- Off the cuts of the arctangent, of `1 - i (a + b x)`, and of `-1 + i (a + b x)`, over ℂ. -/
theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF =>
      ⟨fun _ => Complex.I * env "b", .of_forall fun v => by
        obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads]) hE
        replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
        replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
        simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting] at hc ⊢
        read_rule at hc ⊢
        simp only [hi]
        exact ⟨hi', ((hasStrictDerivAt_affine _ _ v).hasDerivAt.const_mul _).const_add _, mul_ne_zero Complex.I_ne_zero hc.2.2.2.1⟩⟩)
      fun env hc t hF => ⟨fun _ => -1 * Complex.I * env "b", .of_forall fun v => by
        obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads]) hE
        replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
        replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
        simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting] at hc ⊢
        read_rule at hc ⊢
        simp only [hi]
        exact ⟨hi', ((hasStrictDerivAt_affine _ _ v).hasDerivAt.const_mul _).const_add _,
          mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc.2.2.2.1⟩⟩)
    fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  simp only [hi] at ht hN ⊢
  have f1 : ∀ v, 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * v = 1 + -(Complex.I * (env "a" + env "b" * v)) := fun v => by ring
  have f2 : ∀ v, 1 + Complex.I * env "a" + Complex.I * env "b" * v = 1 + Complex.I * (env "a" + env "b" * v) := fun v => by ring
  have f3 : ∀ v, -1 + Complex.I * env "a" + Complex.I * env "b" * v = -1 + Complex.I * (env "a" + env "b" * v) := fun v => by ring
  have f4 : ∀ v, Complex.I * env "a" + Complex.I * env "b" * v = Complex.I * (env "a" + env "b" * v) := fun v => by ring
  have f5 : ∀ v, 1 + -1 * Complex.I * (env "a" + env "b" * v) = 1 + -(Complex.I * (env "a" + env "b" * v)) := fun v => by ring
  simp only [f5] at ht hN
  simp only [f1, f2, f3, f4]
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, m1, m2, hs⟩ := ht
  obtain ⟨hd, he, hp, b0, a1⟩ := hc
  have hz := mem_slitPlane_of_one_sub_and_neg_one_add m1 m2
  have z1 := slitPlane_add_one hz
  have D0 : ∀ q, (powerAwayFromLogCut E).powDefined (Complex.I * (env "a" + env "b" * t)) q := fun q => .inl hz
  have D1 : ∀ q, (powerAwayFromLogCut E).powDefined (1 + Complex.I * (env "a" + env "b" * t)) q := fun q => .inl z1
  have D2 : ∀ q, (powerAwayFromLogCut E).powDefined (-1 + Complex.I * (env "a" + env "b" * t)) q := fun q => .inl m2
  have D3 : ∀ q, (powerAwayFromLogCut E).powDefined (1 + -(Complex.I * (env "a" + env "b" * t))) q := fun q => .inl m1
  have c1 : env "c" * (1 + env "a" ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun c0 => ?_) (inv_ne_zero a1)
    rw [c0, mul_zero, zero_add, mul_assoc, neg_one_mul, neg_eq_zero] at he
    have h1 := (mul_eq_zero.1 he).resolve_right a1
    rw [h1, mul_zero] at hd
    have h2 := (mul_eq_zero.1 hd).resolve_left b0
    exact L.pow.ne_zero _ _ hU (by rw [c0, h1, h2]; ring)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t + env "e" * t ^ 2)
    (V := (1 + Complex.I * (env "a" + env "b" * t)) * (1 - Complex.I * (env "a" + env "b" * t))) (hp.imp_right And.right) c1 (by
      rw [show (1 + Complex.I * (env "a" + env "b" * t)) * (1 - Complex.I * (env "a" + env "b" * t)) = 1 + (env "a" + env "b" * t) ^ 2 by
        linear_combination -(env "a" + env "b" * t) ^ 2 * Complex.I_sq]
      field_simp
      refine mul_left_cancel₀ (pow_ne_zero 2 b0) ?_
      linear_combination (1 + env "a" ^ 2) * env "b" * t * hd + (-(2 * env "a" * env "b" * t + env "b" ^ 2 * t ^ 2)) * he) hU
  have e3 := (J.conj 1 (Complex.I * (env "a" + env "b" * t)) (env "p") J.one (D1 _) (by rw [sub_eq_add_neg]; exact D3 _)).2
  rw [sub_eq_add_neg] at e2 e3
  have e4 : (Complex.I * (env "a" + env "b" * t))⁻¹ = -(Complex.I * (env "a" + env "b" * t)⁻¹) := by
    rw [mul_inv, Complex.inv_I]
    ring
  obtain ⟨-, g2⟩ := J.one_add_pow_quotient_identities L (p := Complex.I * env "n" * 2⁻¹) (D0 _) (D1 _) (D2 _)
  have X : (complexAwayFromLogCut E).exp (env "n" * (complexAwayFromLogCut E).arctan (env "a" + env "b" * t)⁻¹) =
      (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" + env "b" * t)) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * (env "a" + env "b" * t)) (Complex.I * env "n" * 2⁻¹))⁻¹ := by
    rw [(conjugatePowers_arctan E hs).2 _ _ rfl, g2, e4, neg_neg]
  obtain ⟨q1, q2, q3⟩ := J.pow_div_one_add_mul_pow_one_add_div_eq_one L (p := Complex.I * env "n" * 2⁻¹) (D0 _) (D1 _)
  have near : (fun v => (powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * (powerAwayFromLogCut E).pow (Complex.I * (env "a" + env "b" * v) * (1 + Complex.I * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) *
      (powerAwayFromLogCut E).pow ((1 + Complex.I * (env "a" + env "b" * v)) * (Complex.I * (env "a" + env "b" * v))⁻¹) (Complex.I * env "n" * 2⁻¹) * (powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" + env "b" * v))) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹) =ᶠ[𝓝 t]
      fun v => (powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" + env "b" * v))) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹) := by
    refine hN.mono fun v hv => ?_
    have hz := mem_slitPlane_of_one_sub_and_neg_one_add hv.1 hv.2.1
    have := (J.pow_div_one_add_mul_pow_one_add_div_eq_one L (p := Complex.I * env "n" * 2⁻¹) (.inl hz) (.inl (slitPlane_add_one hz))).2.2
    linear_combination (powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" + env "b" * v))) (Complex.I * env "n" * 2⁻¹) * ((powerAwayFromLogCut E).pow (-1 + Complex.I * (env "a" + env "b" * v)) (Complex.I * env "n" * 2⁻¹))⁻¹) * this
  have dz : HasDerivAt (fun v => Complex.I * (env "a" + env "b" * v)) (Complex.I * env "b") t := (hasStrictDerivAt_affine _ _ t).hasDerivAt.const_mul _
  have dn : HasDerivAt (fun v => -(Complex.I * (env "a" + env "b" * v))) (-(Complex.I * env "b")) t := dz.neg
  have n1 := Complex.slitPlane_ne_zero m1
  have n2 := Complex.slitPlane_ne_zero m2
  have dφ := (L.hasDerivAt_pow_div_pow_eq_zero (HasLogarithmicDerivativeAt.of_deriv (dn.const_add 1) n1) (HasLogarithmicDerivativeAt.of_deriv (dz.const_add (-1)) n2)
    (D3 (Complex.I * env "n" * 2⁻¹)) (D2 (Complex.I * env "n" * 2⁻¹)) (by
      rw [show 1 + -(Complex.I * (env "a" + env "b" * t)) = -(-1 + Complex.I * (env "a" + env "b" * t)) by ring, inv_neg]
      ring)).const_mul ((powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p"))
  rw [mul_zero] at dφ
  refine ⟨fun _ => 0, _, 0, fun v z => by rw [zero_add], hasDerivAt_const _ _, dφ.congr_of_eventuallyEq near, ?_, ?_, ?_⟩
  · simp only [hu, hi', D1, D3, true_and, or_true, not_false_eq_true, and_self]
  · simp only [hi', d1, q1, q2, D2, D3, a1, L.pow.ne_zero _ _ (D0 1), L.pow.ne_zero _ _ (D1 1), L.pow_ne (D2 _), true_and, or_true,
      not_false_eq_true, and_self, forall_const]
  · have n0 := near.self_of_nhds
    beta_reduce at n0 ⊢
    rw [e2, e3, X, n0, (L.alg.add _ _ _ (D1 (env "p")) (D1 (Complex.I * env "n" * 2⁻¹))).2,
      show env "p" + -1 * Complex.I * env "n" * 2⁻¹ = env "p" + -(Complex.I * env "n" * 2⁻¹) by ring, (L.alg.add _ _ _ (D3 (env "p")) (L.pow_neg_defined (D3 (Complex.I * env "n" * 2⁻¹)))).2,
      L.pow_neg (D3 (Complex.I * env "n" * 2⁻¹))]
    have h1 := mul_inv_cancel₀ (L.pow_ne (D3 (Complex.I * env "n" * 2⁻¹)))
    generalize ((powerAwayFromLogCut E).pow (-1 + Complex.I * (env "a" + env "b" * t)) (Complex.I * env "n" * 2⁻¹))⁻¹ = x2 at *
    linear_combination (powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * (complexAwayFromLogCut E).ext.fn "u" [t] * (powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" + env "b" * t))) (env "p") *
      (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" + env "b" * t)) (env "p") * (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" + env "b" * t)) (Complex.I * env "n" * 2⁻¹) * x2 * h1

end OSR.Rubi
