module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.QuadraticBinomialRuleCopies
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.body rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting])).2.2
    simpa [eval] using H
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting,Defined,eval,hp,i2,i3,i4] at hz
    normalise [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting,Defined,eval,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting,Defined,eval,hp,i2,i3,i4,factor,mul_zpow]

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.Holds .real := rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.Holds .complex := rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem Section01_01_02_03.hasDerivAt_conjugate_quadratic_powers_reduction (a b c d t : ℝ) (j : ℤ) (pos : 0<j) (cancel : b*c+a*d=0)
    (F : ℝ → ℝ) (s : HasDerivAt F ((a+b*t^2)^(j-1)*(c+d*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(c+d*z^2)^j*(4*(j:ℝ)+1)⁻¹ +
      (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹)*F z) ((a+b*t^2)^j*(c+d*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.hasDerivAt_quadratic_binomial a b t)
  have Q := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.hasDerivAt_quadratic_binomial c d t)
  apply (((((hasDerivAt_id' t).mul P).mul Q).mul_const (4*(j:ℝ)+1)⁻¹).add
      (s.const_mul (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹))).congr_deriv
  reduceSlope [one_mul]
  have jp : 0<(j:ℝ) := by exact_mod_cast pos
  have den : 4*(j:ℝ)+1≠0 := by positivity
  rw [Toolkit.zpow_eq_zpow_sub_one_mul (a+b*t^2) j pos,Toolkit.zpow_eq_zpow_sub_one_mul (c+d*t^2) j pos]
  generalize (a+b*t^2)^(j-1)=U
  generalize (c+d*t^2)^(j-1)=V
  field_simp [den]
  linear_combination -2*(j:ℝ)*t^2*U*V*cancel

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction_holds_real_integer_exponents : rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction.Holds .real := by
  show rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.Holds .real
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp] at st
  have pj := (intValue?_eq_some_iff _ _).1 hp
  have pos := gs rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq_some_iff ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have cancel := gs rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,neg] at cancel
  have denom : 4*env "p"+1≠0 := by linarith
  constructor
  · intro i hi
    have eq : i = ("I1",rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,denom] at hv ⊢
  · intro Φ slopes
    have sl := slopes rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,denom] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,denom] at hv ⊢
    · project [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,step,j0,j1,denom] at st ⊢
      have der := Section01_01_02_03.hasDerivAt_conjugate_quadratic_powers_reduction (env "a") (env "b") (env "c") (env "d") t j jp cancel (Φ "I1") sl
      simpa [pj] using der

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #5: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.body
      rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * P.pow x 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    rw [show P.pow x 4 = x ^ 4 by exact_mod_cast K.pow_int x 4]
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_real : rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_complex : rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_mul_pow_of_opposite_linears

omit [CharZero 𝕜] in
/-- 1.1.2.3 #6: lowering both exponents when `b c + a d = 0`. -/
theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.conditions rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.body
      rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.result rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hp⟩ := hcs
  obtain ⟨-, -, h4⟩ := (signs p).1 hp
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC.mono fun x h =>
    K.defined_add_neg_one h⟩, fun Φ h1 => ⟨⟨⟨hA, hC⟩, Or.inl h4⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hC.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0, K.pow_add_neg_one p hC0]
  have key : (a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p =
        (a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1) := by
    linear_combination -2 * p * t ^ 2 * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) p = V
  trans U * V * ((a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p) /
        ((a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp
    ring
  · rw [key]
    generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.HoldsOffAllCuts .real
  exact rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy.HoldsOffAllCuts .complex
  exact rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.body rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.result rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H6)
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2]
  have hn2 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + a * d / c * P.pow x n) (e := (k1 : 𝕜)) (r := a ^ k1
      * (P.pow x n * d + c) ^ k1 * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + a * d / c * P.pow x n = a * (P.pow x n * d + c)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * P.pow x n) ^ k1 = (P.pow x n * d + c) ^ k1 := by
    rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ]
  have hp3 := L.shift (v := c + d * P.pow x n) (e := (k1 : 𝕜) + q) (r := P.pow (c + d
      * P.pow x n) q * (P.pow x n * d + c) ^ k1) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨H9, hp3.1⟩, ⟨H7, hp1.1⟩, ?_⟩
  ring

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.HoldsOffAllCuts .complex := rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.body rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.result rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨hq, ⟨hd, hb⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  have h3 : a + b * P.pow x n = b * d⁻¹ * (c + d * P.pow x n) := by
    field_simp
    linear_combination -hq
  rw [h3] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ p (.inr hb) h1
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + q) 1 1 0 h5 h2.2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨h0, p1.1⟩, ⟨hd, h4⟩, by ring⟩

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
