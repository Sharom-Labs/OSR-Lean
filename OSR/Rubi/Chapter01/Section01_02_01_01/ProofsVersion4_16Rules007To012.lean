module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSqrtQuadraticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Sine
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction` in the extension, for any domain satisfying
`FractionalPower.PowerDerivativeLaws` whose order relation is irreflexive. -/
theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) (hlt : ∀ x y : 𝕜, I.lt x y → x ≠ y) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.conditions rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.body
      rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.result rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hdisc, hlt', -, -⟩ := hcs
  have hp1 : p + 1 ≠ 0 := fun h => hlt _ _ hlt' (by linear_combination h)
  refine ⟨hF.mono fun v hv => K.defined_add_one hv, fun Φ h1 =>
    ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hp1, hdisc⟩⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hL : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * c)).const_add b
  have hi := K.mul_pow_neg_one (mul_ne_zero hp1 hdisc)
  convert ((hL.mul hD).mul_const (P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).add
    ((h1.const_mul (2 * c * (2 * p + 3) * P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).neg) using 1
  generalize P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hQn]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  simp only [K.pow_two] at hi ⊢
  linear_combination (-X) * hi

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_real : rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real fun _ _ h => ne_of_lt h

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_complex : rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex fun _ _ h e => by
    subst e; exact lt_irrefl _ h.2.2

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.body (rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.integrals[0]!).2 (rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.conditions[0]! ∈ rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.conditions by simp [rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution])
  normalise [rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L (x:ℝ) := b+2*c*x
  let S := Real.sqrt (Q t)
  let u := L t * S⁻¹
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.self_of_nhds))
  have discr : 4*c*Q t-(L t)^2≠0 := by
    intro hz; apply g0
    dsimp [Q,L,a,b,c] at hz
    linear_combination -hz
  have dq := Section01_02_01.hasDerivAt_quadratic_polynomial a b c t
  have dn := Toolkit.hasDerivAt_real_linear b (2*c) t
  have D := Section01_02_01.hasDerivAt_div_sqrt_substitution (Q:=Q) (N:=L) (l:=1) (p:=4*c) (k:=2) dq dn pq one_ne_zero discr
    (by dsimp [L,Q]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,hd,?_⟩
  · exact source
  · simpa [sub_eq_add_neg, L, Q, a,b,c] using near
  · simpa [sub_eq_add_neg,L,Q,a,b,c] using eqv

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `((b + 2 c x) Qᵖ⁺¹)' = 2 c Qᵖ⁺¹ + (p + 1) (4 c Q + b² - 4 a c) Qᵖ` for
`Q = a + b x + c x²`, so `∫ Qᵖ` reduces to `∫ Qᵖ⁺¹` for `p < -1`. -/
theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.conditions rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.body
      rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.result rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction])
  have hnD := hcond (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
    (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction])
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, Defined, eval, hkp] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hplt : p < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((p : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hD : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hnD.2.2
    simp [eval, Toolkit.toInt_two I] at this
    intro h; apply this; linear_combination h
  have hp1 : (p : 𝕜) + 1 ≠ 0 := by
    have : (p : 𝕜) + 1 = ((p + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show p + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((p : 𝕜) + 1) = some (p + 1) := T _ _ (by push_cast; ring)
  set Q : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w + env "c" * w ^ 2 with hQdef
  have hQ : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.body → Q w ≠ 0 := by
    intro w h
    simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, Defined, eval, hkp, Toolkit.toInt_two I] at h
    exact h (by omega)
  have hQt := hQ t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hQ w hw
    simp [Defined, eval, hp, e1, Toolkit.toInt_two I, I.toInt?_cast]
    intro _; exact hw0
  · filter_upwards [hF] with w hw
    have hw0 := hQ w hw
    simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hp, e1, I.toInt?_cast]
    exact ⟨fun _ => hw0, hp1, fun h => hD (by linear_combination h)⟩
  · simp only [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hK : ((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")) ≠ 0 :=
      mul_ne_zero hp1 (fun h => hD (by linear_combination h))
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.integrals.map (·.1)) Φ "x" w)
        rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.result) = fun w =>
          (env "b" + 2 * env "c" * w) * Q w ^ (p + 1) *
            (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ +
          -(2 * env "c" * (2 * (p : 𝕜) + 3)) *
            (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hp, e1, I.toInt?_cast, hQdef]
      try ring_nf
      try simp
    rw [hfun]
    have hQd : HasDerivAt Q (env "b" + 2 * env "c" * t) t := by
      have := (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | rfl | (simp; ring)
    have hZ : HasDerivAt (fun w => Q w ^ (p + 1))
        (((p : 𝕜) + 1) * Q t ^ p * (env "b" + 2 * env "c" * t)) t := by
      have := (hasDerivAt_zpow (p + 1) (Q t) (Or.inl hQt)).comp t hQd
      convert this using 1 <;> first | rfl | (rw [add_sub_cancel_right]; push_cast; ring)
    have hL : HasDerivAt (fun w : 𝕜 => env "b" + 2 * env "c" * w) (2 * env "c") t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * env "c")).const_add (env "b")
    refine (((hL.mul hZ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, eval, Toolkit.toInt_two I, hp, e1, I.toInt?_cast]
    simp only [show env "a" + env "b" * t + env "c" * t ^ 2 = Q t from rfl, zpow_add_one₀ hQt]
    have hQv : Q t = env "a" + env "b" * t + env "c" * t ^ 2 := rfl
    have hDi := mul_inv_cancel₀ (show env "b" ^ 2 + -(4 * env "a" * env "c") ≠ 0 from
      fun h => hD (by linear_combination h))
    have hPi := mul_inv_cancel₀ hp1
    linear_combination (Q t ^ p * ((p : 𝕜) + 1) * ((p : 𝕜) + 1)⁻¹) * hDi + Q t ^ p * hPi +
      (-4 * env "c" * ((p : 𝕜) + 1) *
        (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Q t ^ p) * hQv

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.Holds .real :=
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction.Holds .complex :=
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi
