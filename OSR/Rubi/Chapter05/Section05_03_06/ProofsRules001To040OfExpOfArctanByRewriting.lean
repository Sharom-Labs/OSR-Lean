module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: `exp(n arctan(w))` as powers of `1 - i w` and `1 + i w`

Off the cut of `1 + w²` it is `(1 - i w)^(i n/2)/(1 + i w)^(i n/2)` (`conjugatePowers_arctan`).  Where `i n/2` is an integer, this holds
at every point where `arctan(w)` has a value (`exp_mul_arctan_eq_zpow_div_zpow`), and these rules name no cut. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule001ExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule001ExpOfArctanRewriting.heads rubi05_03_06Rule001ExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule001ExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule001ExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule001ExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule001ExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -(powerAwayFromLogCut E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule003ExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule003ExpOfArctanRewriting.heads rubi05_03_06Rule003ExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule003ExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule003ExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule003ExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule003ExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t) (V := 1 + env "d" * t * (env "c")⁻¹) hp hc0
    (by field_simp) hU
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.pow_product_mul_quotient_eq_mul_left_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + -1 * Complex.I * env "n" * 2⁻¹)
    (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.pow_product_mul_quotient_eq_mul_left_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + -1 * Complex.I * env "n" * 2⁻¹)
    (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * (powerAwayFromLogCut E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * (powerAwayFromLogCut E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c") (env "p") * (complexAwayFromLogCut E).ext.fn "u" [t] * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule037ExpOfArctanOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule037ExpOfArctanOfLinearRewriting.heads rubi05_03_06Rule037ExpOfArctanOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule037ExpOfArctanOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide)) fun env h0 _ v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
      rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
      simp) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule037ExpOfArctanOfLinearRewriting.heads) (by simp [rubi05_03_06Rule037ExpOfArctanOfLinearRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule037ExpOfArctanOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * env "c" + -1 * Complex.I * env "b" * env "c" * t = 1 + -(Complex.I * (env "c" * (env "a" + env "b" * t))) := by ring
  have eB : 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * t = 1 + Complex.I * (env "c" * (env "a" + env "b" * t)) := by ring
  have eZ : 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 = 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting.heads rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide)) fun env h0 _ v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
      rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
      simp) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting.heads) (by simp [rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * env "c" + -1 * Complex.I * env "b" * env "c" * t = 1 + -(Complex.I * (env "c" * (env "a" + env "b" * t))) := by ring
  have eB : 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * t = 1 + Complex.I * (env "c" * (env "a" + env "b" * t)) := by ring
  have eZ : 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 = 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads) (by simp [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * t = 1 + -(Complex.I * (env "a" + env "b" * t)) := by ring
  have eB : 1 + Complex.I * env "a" + Complex.I * env "b" * t = 1 + Complex.I * (env "a" + env "b" * t) := by ring
  have eZ : 1 + (env "a" + env "b" * t) ^ 2 = 1 + (env "a" + env "b" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, he, hp, b0, a1⟩ := hc
  have c1 : env "c" * (1 + env "a" ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun c0 => ?_) (inv_ne_zero a1)
    rw [c0, mul_zero, zero_add, mul_assoc, neg_one_mul, neg_eq_zero] at he
    have h1 := (mul_eq_zero.1 he).resolve_right a1
    rw [h1, mul_zero] at hd
    have h2 := (mul_eq_zero.1 hd).resolve_left b0
    exact L.pow.ne_zero _ _ hU (by rw [c0, h1, h2]; ring)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t + env "e" * t ^ 2) (V := 1 + (env "a" + env "b" * t) ^ 2) (hp.imp_right And.right) c1
    (by 
      field_simp
      refine mul_left_cancel₀ (pow_ne_zero 2 b0) ?_
      linear_combination (1 + env "a" ^ 2) * env "b" * t * hd + (-(2 * env "a" * env "b" * t + env "b" ^ 2 * t ^ 2)) * he) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(powerAwayFromLogCut E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * (complexAwayFromLogCut E).ext.fn "u" [t] * e1

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hu, hU⟩, hA⟩ := ht
  obtain ⟨_, k, hk⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · ring

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hU, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = env "p" + ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have dp : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + -(k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (-k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (-k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => env "c" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hU, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + Complex.I * env "n" * 2⁻¹ = env "p" + ((k : ℤ) : ℂ) := by rw [← hk]
  have dp : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + (k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => (env "c" ^ k)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hm, hU⟩, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = env "p" + ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have dp : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + -(k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (-k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (-k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => env "c" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hm, hU⟩, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + Complex.I * env "n" * 2⁻¹ = env "p" + ((k : ℤ) : ℂ) := by rw [← hk]
  have dp : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + (k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => (env "c" ^ k)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

end OSR.Rubi
