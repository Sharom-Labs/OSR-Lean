module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootsOfRealSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRefutationsAtProportionalLinearFactors -- shake: keep (export discovers the refutations here)
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.conditions rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.body
      rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hD, hs, hm⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  obtain ⟨hF1, hF2⟩ := hF
  have hA := K.ne_zero _ _ hF1.self_of_nhds
  have hC := K.ne_zero _ _ hF2.self_of_nhds
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, hF2.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨hD, hm1⟩⟩, ?_⟩
  convert (((K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hF1.self_of_nhds)).mul
    (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hF2.self_of_nhds))).mul_const
    (P.pow ((b * c + -(a * d)) * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hA, K.pow_add_one n hC]
  have hi := K.mul_pow_neg_one (mul_ne_zero hD hm1)
  generalize P.pow ((b * c + -(a * d)) * (m + 1)) (-1) = Di at hi ⊢
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) n = Y
  obtain rfl : n = -m - 2 := by linear_combination hs
  linear_combination (-(X * Y)) * hi

theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_real : rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_complex : rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_real_integer_exponents : rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "b")*t := by tauto
  have sq : (Real.sqrt ((env "b")*t))^2 = (env "b")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "b")*t))^4 = ((env "b")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "b")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : 0<((env "c")+((env "d")*((Real.sqrt ((env "b")*t))^2)*((env "b")⁻¹))) := by
    simplifyExpr [sq,fourth]
    field_simp [nz]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "c")+((env "d")*(u^2)*((env "b")⁻¹)))) (Real.sqrt ((env "b")*t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution] at eq
      subst g
      simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.substs "x" "I1" t=(Real.sqrt ((env "b")*t)) := by simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      grind
  · intro Φ deriv
    have slope := deriv (rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "b")*z) (env "b") t := by simpa using (hasDerivAt_id t).const_mul (env "b")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2*(env "b")⁻¹)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        rw [show env "d"*(env "b"*t)*(env "b")⁻¹=env "d"*t by field_simp]
        field_simp [*]

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Partial fractions of `1/((a + b x) (c + d x))`, in any interpretation. -/
theorem rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.conditions rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.body rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.result
      rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.productBCMinusProductAD (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion])
  simp [Condition.Holds, Defined, eval] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, Defined, eval, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hK]
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, Defined, eval, Toolkit.toInt_neg_one] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion, eval, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.Holds .real := rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion_holds_complex_integer_exponents : rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion.Holds .complex := rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `((a + b x)^(m+1) (c + d x)^(n+1))' = (m + 1) (b c - a d) (a + b x)^m (c + d x)^n`
when `m + n + 2 = 0`. -/
theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.conditions rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.body rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.result := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm])
  have hE := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))
    (by simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm])
  have hM := hc (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, Defined, eval, hkn] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hjk : j = -k - 2 := by
    have := hE.2.2
    simp [eval, hm, hn] at this
    have h' : ((k + j + 2 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination this
    have := (Int.cast_eq_zero (α := 𝕜)).1 h'
    omega
  subst hjk
  have hk1 : k ≠ -1 := by
    intro h; apply hM.2.2; simp [eval, hm, h]
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
    have := hK.2.2; simpa [eval] using this
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? (-(k : 𝕜) - 2 + 1) = some (-k - 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? (-(k : 𝕜) - 2) = some (-k - 2) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? (-1 + -(k : 𝕜)) = some (-1 - k) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? (-2 - (k : 𝕜)) = some (-2 - k) := T _ _ (by push_cast; ring)
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by
    have : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show k + 1 ≠ 0 by omega)
  simp only [hm, hn] at hkm hkn
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.body →
      (k < 0 → env "a" + env "b" * w ≠ 0) ∧ (-k - 2 < 0 → env "c" + env "d" * w ≠ 0) := by
    intro w h
    simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, Defined, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5] at h
    exact ⟨h.1, fun hk => h.2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hA, hC⟩ := hD w hw
    simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, Defined, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5, Toolkit.toInt_neg_one I, hKv,
      hm1]
    exact ⟨fun h => hA (by omega), fun h => hC (by omega)⟩
  · have hAt : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hCt : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ -k - 2 := by
      by_cases h : -k - 2 < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.result) = fun w =>
        (env "a" + env "b" * w) ^ (k + 1) * (env "c" + env "d" * w) ^ (-k - 2 + 1) *
          ((env "b" * env "c" + -(env "a" * env "d")) * ((k : 𝕜) + 1))⁻¹ := by
      funext w
      simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5, Toolkit.toInt_neg_one I]
      try ring_nf
      try simp
    rw [hfun]
    have hA' : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hC' : HasDerivAt (fun w : 𝕜 => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hPA := (hasDerivAt_zpow (k + 1) _ (by
      rcases hAt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))).comp t hA'
    have hPC := (hasDerivAt_zpow (-k - 2 + 1) _ (by
      rcases hCt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))).comp t hC'
    refine ((hPA.mul hPC).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5]
    rw [Toolkit.zpow_add_one_of _ k hAt, Toolkit.zpow_add_one_of _ (-k - 2) hCt]
    have hDi := mul_inv_cancel₀ hKv
    have hPi := mul_inv_cancel₀ hm1
    linear_combination ((env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ (-k - 2) *
        ((k : 𝕜) + 1) * ((k : 𝕜) + 1)⁻¹) * hDi +
      ((env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ (-k - 2)) * hPi

theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.Holds .real := rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm.Holds .complex := rubi01_01_01_02Version4_16Rule004TwoLinearPowersClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.conditions rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.body rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.result rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.integrals := by
  intro env hc t hF
  have hE := (hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting])).2.2
  simp [eval] at hE
  have key : ∀ w : 𝕜, env "a" * env "c" + env "b" * env "d" * w ^ 2 =
      (env "a" + env "b" * w) * (env "c" + env "d" * w) := fun w => by
    linear_combination (-w) * hE
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, Defined, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I] at hw ⊢
    rw [key w]; simpa [not_or] using hw
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I]
    rw [key t, mul_inv, mul_comm]

theorem rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.Holds .real := rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_complex_integer_exponents : rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting.Holds .complex := rubi01_01_01_02Version4_16Rule002OneOverTwoLinearsRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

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

/-- 1.1.1.2 #34 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution_not_holds_real : ¬rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.substitution_integral_defined rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution h
    (fun s => 1)
    (by real_defined [rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_01_02Rule034OneOverTwoSqrtsOfLinearSubstitution, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_01_02.real_root_sq_and_hasDerivAt (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.real.root w 2) (1 / (2 * FieldInterpretation.real.root u 2)) u := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem Section01_01_01_02.complex_root_sq_and_hasDerivAt (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.complex.root w 2) (1 / (2 * FieldInterpretation.complex.root u 2)) u := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

theorem Section01_01_01_02.real_eventually_rootDefined_and_root_ne_zero (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
  (h0 : FieldInterpretation.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.real.rootDefined w 2 ∧ FieldInterpretation.real.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

theorem Section01_01_01_02.complex_eventually_rootDefined_and_root_ne_zero (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.complex.rootDefined w 2 ∧ FieldInterpretation.complex.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymbolicDerivative.FnC.sqrt_ne_zero hw⟩

/-- #31: the substitution `u = sqrt (b x)`. -/
theorem rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.conditions rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.body
      rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.result rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.integrals rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hR, hC⟩, hD⟩ := hF
  obtain ⟨hR0, hC0⟩ : I.root (b * t) 2 ≠ 0 ∧ I.root (c + d * t) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have hb : b ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : c + d * I.root (b * t) 2 ^ 2 * b⁻¹ = c + d * t := by
    rw [hr2]
    field_simp
  have hc : ContinuousAt (fun u : 𝕜 => c + d * u ^ 2 * b⁻¹) (I.root (b * t) 2) := by fun_prop
  have hn := hc.eventually (h4.symm ▸ near _ hC.self_of_nhds hC0)
  refine ⟨⟨hR, ⟨Or.inl hb, hn.mono fun u h => h.1⟩, hn.mono fun u h => Or.inl h.2⟩,
    fun Φ hΦ => ⟨Or.inl hb, ?_⟩⟩
  have di : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  convert (hΦ.comp t (dr.comp t di)).const_mul (2 * b⁻¹) using 1
  · rfl
  rw [h4]
  generalize I.root (c + d * t) 2 = r at *
  generalize I.root (b * t) 2 = s at *
  field_simp

theorem rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_real : rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Section01_01_01_02.real_root_sq_and_hasDerivAt Section01_01_01_02.real_eventually_rootDefined_and_root_ne_zero

theorem rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_complex : rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule031OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section01_01_01_02.complex_root_sq_and_hasDerivAt Section01_01_01_02.complex_eventually_rootDefined_and_root_ne_zero

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_02Rule051TwoLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_02Rule051TwoLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_02Rule051TwoLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_02Rule051TwoLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq, hs, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  obtain ⟨h4, h5⟩ := R.mul (a + b * x) (c + d * x)
    (by rwa [show a + b * x + (c + d * x) = a + c by linear_combination x * hq]) h1 h2
    (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  rw [← h5] at h0 ⊢
  rw [show a * c + -1 * b * (a + -1 * c) * x + -1 * b ^ 2 * x ^ 2 = (a + b * x) * (c + d * x) by
    linear_combination (-(a * x) - b * x ^ 2) * hq]
  exact ⟨⟨h4, h0⟩, rfl⟩

theorem rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting_holds_real : rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .real := rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting_holds_complex : rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule030OneOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed expression and leave out the cuts of its two logarithms and arctangent. -/
def rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions ++
    [.ne (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")),
    .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)),
    .app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))) (.int 2))] }

def rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem complex_thirds_domain (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

private theorem complex_two_thirds_domain (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (2 * 3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (2 * 3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((or_iff_of_two_thirds_not_int (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

private theorem complex_sqrt_three_sq : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := by
  apply InterpretationLaws.complex.root_sq
  exact ⟨intValue_complex_two, Or.inl (by simp)⟩

private theorem rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF e he => ?_
  simp only [rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
    forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  set K := PowerDerivativeLaws.complexWithHeads E
  have pr (u p : ℂ) : (PowerExtension.complexWithHeads E).pow u p = u ^ p := rfl
  have gt (u v : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).lt u v ↔ u.im = 0 ∧ v.im = 0 ∧ u.re < v.re := Iff.rfl
  have toInt (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).toInt? u = intValue? u := rfl
  simp only [toInt, intValue_complex_neg_one, Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies, zpow_neg_one, K.pow_neg_one, one_mul, intValue?_eq_some_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complex_thirds_domain, complex_two_thirds_domain, pr, gt, Complex.zero_re, Complex.zero_im, true_and, and_true] at hc hF
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  obtain ⟨⟨_, qim, qpos⟩, b0, d0, det⟩ := hc
  let q := (d * b⁻¹) ^ (3⁻¹ : ℂ)
  let S := ComplexFunctions.sqrt (3 : ℂ)
  have sq0 : S ≠ 0 := by intro h; have e := complex_sqrt_three_sq; change S ^ 2 = 3 at e; norm_num [h] at e
  have qdom : d * b⁻¹ ∈ Complex.slitPlane := by
    rw [show d * b⁻¹ = ((d * b⁻¹).re : ℂ) by apply Complex.ext <;> simp [qim, b, d]]
    exact Complex.ofReal_mem_slitPlane.2 qpos
  have q0 : q ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero qdom))
  have hu := hF.mono fun v hv => hv.1.1.2
  have hv := hF.mono fun v hv => hv.1.2.2
  obtain ⟨dL, dA⟩ := complex_cube_root_quotient_varies (q := q) (s := S) (k := 1) det q0 sq0 one_ne_zero hu hv
  have sq (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).root u 2 = ComplexFunctions.sqrt u := rfl
  have sr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined 3 2 :=
    ⟨intValue_complex_two, .inl (by simp)⟩
  have idNeg (u : ℂ) (h : u ≠ 0) : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → u ≠ 0) :=
    ⟨-1, by simp, fun _ => h⟩
  have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := ⟨-1, by simp, fun _ => trivial⟩
  rcases he with rfl | rfl | rfl
  · refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], .inl ?_⟩
    refine ⟨fun _ => d, .of_forall fun v => ⟨?_, d0⟩⟩
    simpa only [evalWithPowers, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_self, mul_one] using
        ((hasDerivAt_id' v).const_mul d).const_add c
  · refine ⟨?_, .inl ?_⟩
    · filter_upwards [hu, hv] with v hU hV
      read_rule
      simp only [K.pow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff,
        complex_thirds_domain, pr, sq, neg_one_mul, mul_one, K.pow_two, Int.reduceLT, true_implies]
      let z := (c + d * v) ^ (3⁻¹ : ℂ)
      have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
      refine ⟨⟨⟨.inl (idNeg b b0), .inl at3, qdom⟩, .inl at3, hU⟩, ⟨.inl at3, hV⟩, .inl (idNeg z z0)⟩
    · simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, pr, one_mul, mul_one, neg_one_mul, ← sub_eq_add_neg]
      simpa only [one_mul] using dL
  · refine ⟨?_, ?_⟩
    · filter_upwards [hu, hv] with v hU hV
      read_rule
      simp only [K.pow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff,
        complex_thirds_domain, pr, sq, neg_one_mul, mul_one, K.pow_two, Int.reduceLT, true_implies]
      let z := (c + d * v) ^ (3⁻¹ : ℂ)
      have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
      exact ⟨⟨⟨⟨⟨.inl (idNeg b b0), .inl at3, qdom⟩, .inl at3, hU⟩,
        ⟨sr, .inl at3, hV⟩, .inl (idNeg (S * z) (mul_ne_zero sq0 z0))⟩, sr, .inl (idNeg S sq0)⟩,
        .inl ⟨2, by norm_num, by omega⟩⟩
    · simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, K.pow_two, pr, sq, one_mul, mul_one]
      have eq (v : ℂ) : 2 * q * (a + b * v) ^ (3⁻¹ : ℂ) *
          (S * (c + d * v) ^ (3⁻¹ : ℂ))⁻¹ + S⁻¹ =
            (1 + 2 * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹)) * S⁻¹ := by
        rw [mul_inv_rev]; ring
      dsimp only [q, S, a, b, c, d] at eq
      simp_rw [eq]
      exact dA

/-- Instance: `a = 2`, `b = c = d = 1`, at `x = 0`. -/
theorem rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads])
    (fun E _ => rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_thin E) fun E _ env hc t hF hC => ?_
  simp only [rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
    forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  have pr (u p : ℂ) : (powerAwayFromLogCut E).pow u p = u ^ p := rfl
  have toInt (u : ℂ) : (complexAwayFromLogCut E).toInt? u = intValue? u := rfl
  have gt (u v : ℂ) : (complexAwayFromLogCut E).lt u v ↔ u.im = 0 ∧ v.im = 0 ∧ u.re < v.re := Iff.rfl
  have sq (u : ℂ) : (complexAwayFromLogCut E).root u 2 = ComplexFunctions.sqrt u := rfl
  have sr : (complexAwayFromLogCut E).rootDefined 3 2 := ⟨intValue_complex_two, .inl (by simp)⟩
  have ac (u : ℂ) : (complexAwayFromLogCut E).arctan u = ComplexFunctions.arctan u := rfl
  have ad (u : ℂ) : (complexAwayFromLogCut E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane := Iff.rfl
  have lc (u : ℂ) : (complexAwayFromLogCut E).ln u = Complex.log u := rfl
  have ld (u : ℂ) : (complexAwayFromLogCut E).lnDefined u ↔ u ∈ Complex.slitPlane := Iff.rfl
  have pd (z : ℂ) : (powerAwayFromLogCut E).powDefined z (3⁻¹) ↔ z ∈ Complex.slitPlane := complex_thirds_domain E z
  have pd₂ (z : ℂ) : (powerAwayFromLogCut E).powDefined z (2 * 3⁻¹) ↔ z ∈ Complex.slitPlane := complex_two_thirds_domain E z
  have pneg (z : ℂ) : z ^ (-1 : ℂ) = z⁻¹ := by simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one] using Complex.cpow_intCast z (-1)
  have ptwo (z : ℂ) : z ^ (2 : ℂ) = z ^ (2 : ℕ) := Complex.cpow_natCast z 2
  simp only [pr, pneg, ptwo, toInt, intValue?_eq_some_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int,
    pd, pd₂, gt, sq, ac, ad, lc, ld, Complex.zero_re, Complex.zero_im, true_and, and_true, one_mul, mul_one,
    neg_one_mul, ← sub_eq_add_neg] at hc hF hC ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let q := (d * b⁻¹) ^ (3⁻¹ : ℂ)
  let S := ComplexFunctions.sqrt (3 : ℂ)
  obtain ⟨⟨_, qim, qpos⟩, b0, d0, _⟩ := hc
  have sq0 : S ≠ 0 := by intro h; have e := complex_sqrt_three_sq; change S ^ 2 = 3 at e; norm_num [h] at e
  have qdom : d * b⁻¹ ∈ Complex.slitPlane := by
    rw [show d * b⁻¹ = ((d * b⁻¹).re : ℂ) by apply Complex.ext <;> simp [qim, b, d]]
    exact Complex.ofReal_mem_slitPlane.2 qpos
  have q3 : q ^ 3 * b = d := by
    change ((d * b⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * b = d
    rw [← Complex.cpow_nat_mul, show (↑(3 : ℕ) * 3⁻¹ : ℂ) = 1 by norm_num, Complex.cpow_one,
      mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have hu := hF.mono fun v hv => hv.1.1.2
  have lin (z m : ℂ) : HasDerivAt (fun v => z + m * v) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  have idNeg (u : ℂ) (h : u ≠ 0) : (∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → u ≠ 0)) :=
    ⟨-1, by simp, fun _ => h⟩
  have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := ⟨-1, by simp, fun _ => trivial⟩
  have arg (v : ℂ) : 2 * q * (a + b * v) ^ (3⁻¹ : ℂ) * (S * (c + d * v) ^ (3⁻¹ : ℂ))⁻¹ + S⁻¹ =
      (1 + 2 * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹)) * S⁻¹ := by
    rw [mul_inv_rev]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hC] with v hU ⟨hV, hL, hA⟩
    let z := (c + d * v) ^ (3⁻¹ : ℂ)
    have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
    have qd : ((∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → b ≠ 0)) ∨ (powerAwayFromLogCut E).powDefined b (-1)) ∧
        ((∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True)) ∨ (powerAwayFromLogCut E).powDefined 3 (-1)) ∧
        d * b⁻¹ ∈ Complex.slitPlane := ⟨.inl (idNeg b b0), .inl at3, qdom⟩
    have den := mul_ne_zero (two_ne_zero (α := ℂ)) d0
    repeat' first
      | assumption
      | exact Or.inl at3
      | exact Or.inl (idNeg d d0)
      | exact Or.inl (idNeg (2 * d) den)
      | exact Or.inl (idNeg (S * z) (mul_ne_zero sq0 z0))
      | exact Or.inl (idNeg S sq0)
      | exact Or.inl (idNeg z z0)
      | apply And.intro
  · obtain ⟨hV, hL, hA⟩ := hC.self_of_nhds
    rw [show 2 * (env "d" * (env "b")⁻¹) ^ (3⁻¹ : ℂ) * (env "a" + env "b" * t) ^ (3⁻¹ : ℂ) *
      (ComplexFunctions.sqrt 3 * (env "c" + env "d" * t) ^ (3⁻¹ : ℂ))⁻¹ + (ComplexFunctions.sqrt 3)⁻¹ = _ from arg t] at hA
    have D := hasDerivAt_complex_cube_root_quotient (q := q) (k := 1) (lin a b) (lin c d) hu.self_of_nhds hV q3 d0
      complex_sqrt_three_sq hA (by simpa only [one_mul] using hL)
    have pp (z : ℂ) : z ^ (2 * 3⁻¹ : ℂ) = (z ^ (3⁻¹ : ℂ)) ^ 2 := Complex.cpow_nat_mul z 2 3⁻¹
    rw [pp]
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp only
    rw [one_mul, ← arg]
    rw [mul_inv_rev]
    ring

end OSR.Rubi
