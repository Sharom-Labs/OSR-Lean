module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq_some_iff _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #4: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.conditions rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.body
      rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.result rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.integrals
      rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ (-(2 * N))) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_real : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_complex : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n + 1) (r := (P.pow x n)⁻¹ * x) (-1) 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := -1 * n + 1 + -1) (r := (P.pow x n)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H11 ⊢
  have hp6 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p * (b * P.pow x n + c * P.pow x n ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1 + -1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H8, hp1.1⟩, H11⟩, ⟨⟨⟨hp2.1, ⟨H8, hp1.1⟩, hp6.1⟩, mul_ne_zero (H7) (H1)⟩,
      mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) p = X2 at *
  generalize eD1 : n * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, Ho1, hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : 2 * n ≠ 0 := by
    rw [show 2 * n = 2 * n by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : p = (-n - 1) / (2 * n) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1)) (r := P.pow x n
      * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1) + -1) (r := P.pow x n
      * (x ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H9 ⊢
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2 * n)) * (b
      * P.pow x n + c * P.pow x n ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1 + -1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2
      * n))) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn2 : n - 1 ≠ 0 := fun h => Ho1 ⟨-1, by
    rw [show (-n - 1) / (2 * n) = -1 by
      have h : -n - 1 = -1 * (2 * n) := by linear_combination 1 * h
      field_simp; linear_combination h]; push_cast; rfl⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) = ((n - 1) * P.pow x n * b
        * c) / (2 * x) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) ((L.pow_ne H6))) (H4)) (H5))
        (mul_ne_zero (by norm_num) ((L.pow.ne_zero _ _ H6)))
  refine ⟨⟨hp6.1, ⟨H6, hp1.1⟩, hp7.1⟩, ⟨⟨⟨⟨H6, hp1.1⟩, hp7.1⟩, hp2.1, hn3⟩, H5⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn4 : (-n - 1) / (2 * n) + 1 ≠ 0 := by
    rw [show (-n - 1) / (2 * n) + 1 = ((n - 1)) / (2 * n) by (field_simp; ring)]
    exact div_ne_zero (hn2) (mul_ne_zero (by norm_num) (H3))
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) ((-n - 1) / (2 * n)) = X2 at *
  generalize eD1 : (-n - 1) / (2 * n) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
