module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: a locally constant factor -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.heads : List HeadSemantics := []

theorem rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.body rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.result rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, ⟨k, hk⟩⟩ := hc
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ dU
  have V0 := L.pow.ne_zero _ _ dV
  have d0 : env "d" ≠ 0 := fun h => U0 (by
    have e0 : env "e" = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  have hr := ic.arcsin_root _ hf
  rw [show 1 - (env "c" * t) ^ 2 = (1 + -1 * env "c" ^ 2 * t ^ 2) by ring] at hr
  have eUV : env "e" * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = -1 * env "d" ^ 2 * env "g" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by
    linear_combination (env "d" + env "e" * t) * h1 - env "g" * t ^ 2 * h2
  have Z0 : (1 + -1 * env "c" ^ 2 * t ^ 2) ≠ 0 := fun h => by
    rw [h, mul_zero] at eUV
    have e0 := (mul_eq_zero.1 eUV).resolve_right (mul_ne_zero U0 V0)
    have c0 : env "c" = 0 := by simpa [e0, d0] using h2
    simp [c0] at h
  have hZ : ∀ s, P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr Z0
  have dUq : P.powDefined (env "d" + env "e" * t) (env "q") := by
    have h3 := L.pow.shift_defined _ _ (-k) dU
    rwa [show env "p" + ((-k : ℤ) : 𝕜) = env "q" by push_cast; linear_combination hk] at h3
  have eUp : P.pow (env "d" + env "e" * t) (env "p") = P.pow (env "d" + env "e" * t) (env "q") * (env "d" + env "e" * t) ^ k := by
    rw [← L.pow.pow_add_int _ _ _ U0]
    congr 1
    linear_combination hk
  have eUk : P.pow (env "d" + env "e" * t) (env "p" + -1 * env "q") = (env "d" + env "e" * t) ^ k := by rw [hk, L.pow.pow_int]
  have dUk : P.powDefined (env "d" + env "e" * t) (env "p" + -1 * env "q") := hk ▸ L.pow.int_defined _ _ U0
  have sU : HasLogarithmicDerivativeAt (fun v => (env "d" + env "e" * v)) (env "e" * (env "d" + env "e" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")) U0
  have sV : HasLogarithmicDerivativeAt (fun v => (env "f" + env "g" * v)) (env "g" * (env "f" + env "g" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")) V0
  have sZ : HasLogarithmicDerivativeAt (fun v => (1 + -1 * env "c" ^ 2 * v ^ 2)) (-2 * env "c" ^ 2 * t * (1 + -1 * env "c" ^ 2 * t ^ 2)⁻¹) t :=
    .of_deriv ((((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)).const_add 1).congr_deriv (by
      push_cast
      ring)) Z0
  have key : (env "e" * (env "f" + env "g" * t) + env "g" * (env "d" + env "e" * t)) * (1 + -1 * env "c" ^ 2 * t ^ 2) + 2 * env "c" ^ 2 * t * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : env "d" * _ = 0)).resolve_left d0
    linear_combination (env "d" * (1 + env "c" ^ 2 * t ^ 2) + 2 * t * env "e") * h1 + 2 * t * env "f" * h2
  have slope : env "e" * (env "d" + env "e" * t)⁻¹ + env "g" * (env "f" + env "g" * t)⁻¹ + -(-2 * env "c" ^ 2 * t * (1 + -1 * env "c" ^ 2 * t ^ 2)⁻¹) = 0 := by
    generalize (env "d" + env "e" * t) = u at *
    generalize (env "f" + env "g" * t) = v at *
    generalize (1 + -1 * env "c" ^ 2 * t ^ 2) = z at *
    field_simp
    linear_combination key
  have d1 := dUq
  have d2 := dV
  have d3 : P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") := hZ _
  have hφ := (((sU.pow L d1).mul (sV.pow L d2)).mul (sZ.pow L d3).inv).hasDerivAt_zero (by
    linear_combination (env "q") * slope)
  have y := L.alg.ne_zero _ _ d3
  have hZq := hZ (env "q")
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "q") * P.pow (env "f" + env "g" * v) (env "q") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "q"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ sU sV sZ
     beta_reduce
     rw [eUp, eUk]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") = y1 at *
     field_simp
     try ring)

theorem rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.heads], fun E _ => rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.heads], fun E _ => rubi05_01_03Rule033TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.heads : List HeadSemantics := []

theorem rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.body rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.result rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, ⟨k, hk⟩⟩ := hc
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ dU
  have V0 := L.pow.ne_zero _ _ dV
  have d0 : env "d" ≠ 0 := fun h => U0 (by
    have e0 : env "e" = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  rw [show 1 - (env "c" * t) ^ 2 = (1 + -1 * env "c" ^ 2 * t ^ 2) by ring] at hr
  have eUV : env "e" * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = -1 * env "d" ^ 2 * env "g" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by
    linear_combination (env "d" + env "e" * t) * h1 - env "g" * t ^ 2 * h2
  have Z0 : (1 + -1 * env "c" ^ 2 * t ^ 2) ≠ 0 := fun h => by
    rw [h, mul_zero] at eUV
    have e0 := (mul_eq_zero.1 eUV).resolve_right (mul_ne_zero U0 V0)
    have c0 : env "c" = 0 := by simpa [e0, d0] using h2
    simp [c0] at h
  have hZ : ∀ s, P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr Z0
  have dUq : P.powDefined (env "d" + env "e" * t) (env "q") := by
    have h3 := L.pow.shift_defined _ _ (-k) dU
    rwa [show env "p" + ((-k : ℤ) : 𝕜) = env "q" by push_cast; linear_combination hk] at h3
  have eUp : P.pow (env "d" + env "e" * t) (env "p") = P.pow (env "d" + env "e" * t) (env "q") * (env "d" + env "e" * t) ^ k := by
    rw [← L.pow.pow_add_int _ _ _ U0]
    congr 1
    linear_combination hk
  have eUk : P.pow (env "d" + env "e" * t) (env "p" + -1 * env "q") = (env "d" + env "e" * t) ^ k := by rw [hk, L.pow.pow_int]
  have dUk : P.powDefined (env "d" + env "e" * t) (env "p" + -1 * env "q") := hk ▸ L.pow.int_defined _ _ U0
  have sU : HasLogarithmicDerivativeAt (fun v => (env "d" + env "e" * v)) (env "e" * (env "d" + env "e" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")) U0
  have sV : HasLogarithmicDerivativeAt (fun v => (env "f" + env "g" * v)) (env "g" * (env "f" + env "g" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")) V0
  have sZ : HasLogarithmicDerivativeAt (fun v => (1 + -1 * env "c" ^ 2 * v ^ 2)) (-2 * env "c" ^ 2 * t * (1 + -1 * env "c" ^ 2 * t ^ 2)⁻¹) t :=
    .of_deriv ((((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)).const_add 1).congr_deriv (by
      push_cast
      ring)) Z0
  have key : (env "e" * (env "f" + env "g" * t) + env "g" * (env "d" + env "e" * t)) * (1 + -1 * env "c" ^ 2 * t ^ 2) + 2 * env "c" ^ 2 * t * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : env "d" * _ = 0)).resolve_left d0
    linear_combination (env "d" * (1 + env "c" ^ 2 * t ^ 2) + 2 * t * env "e") * h1 + 2 * t * env "f" * h2
  have slope : env "e" * (env "d" + env "e" * t)⁻¹ + env "g" * (env "f" + env "g" * t)⁻¹ + -(-2 * env "c" ^ 2 * t * (1 + -1 * env "c" ^ 2 * t ^ 2)⁻¹) = 0 := by
    generalize (env "d" + env "e" * t) = u at *
    generalize (env "f" + env "g" * t) = v at *
    generalize (1 + -1 * env "c" ^ 2 * t ^ 2) = z at *
    field_simp
    linear_combination key
  have d1 := dUq
  have d2 := dV
  have d3 : P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") := hZ _
  have hφ := (((sU.pow L d1).mul (sV.pow L d2)).mul (sZ.pow L d3).inv).hasDerivAt_zero (by
    linear_combination (env "q") * slope)
  have y := L.alg.ne_zero _ _ d3
  have hZq := hZ (env "q")
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "q") * P.pow (env "f" + env "g" * v) (env "q") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "q"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ sU sV sZ
     beta_reduce
     rw [eUp, eUk]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") = y1 at *
     field_simp
     try ring)

theorem rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.heads rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.heads], fun E _ => rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.heads rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting.heads], fun E _ => rubi05_01_03Rule034TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
