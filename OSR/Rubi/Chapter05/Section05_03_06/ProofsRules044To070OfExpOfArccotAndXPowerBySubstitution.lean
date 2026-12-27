module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: exponentials of `arctan(1/(a x))` with the substitution `y = 1/x`

With `w = 1/(a x)` the exponential is `(1 - i w)^(i n/2) (1 + i w)^(-i n/2)` off the cut of `1 + w²`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule044ExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule044ExpOfArccotSubstitution.heads rubi05_03_06Rule044ExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule044ExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule044ExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule044ExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule044ExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule046ExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule046ExpOfArccotSubstitution.heads rubi05_03_06Rule046ExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule046ExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule046ExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule046ExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule046ExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨_, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨_, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, mul_assoc, e1]
    simp only [inv_pow]
    field_simp
  · clear hcd; simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, ← e1]
    field_simp
  · clear hcd; simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨(powerAwayFromLogCut E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads) (by simp [rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, ← e1]
    field_simp
  · clear hcd; simp [t0, *]
  · linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * z * r4

end OSR.Rubi
