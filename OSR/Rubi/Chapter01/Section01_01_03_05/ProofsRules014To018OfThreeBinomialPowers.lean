module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.ProportionalFactors

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  rcases hr : intValue? (env "r") with _|jr
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hr] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0] at sourceW
    normalise [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0]
    all_goals aesop

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.body
      rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting])
  have hmn : env "mn" = -env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkr] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have knq : I.toInt? (env "n" * env "q") = some (n * q) := T _ _ (by rw [hn, hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have hflip : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0 →
      env "d" + env "c" * w ^ n ≠ 0 := by
    intro w hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  have hpow : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → w ^ (n * q) ≠ 0 := by
    intro w hw
    rcases hw with hw | rfl
    · exact zpow_ne_zero _ hw
    · simp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knq, Toolkit.toInt_neg_one]
    have hw' : n < 0 → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwq : n * q < 0 → w ≠ 0 := fun hnq => h0.resolve_right (fun h => by subst h; simp at hnq)
    exact ⟨⟨⟨⟨hw', h2⟩, hw', fun hq0 => hflip w h0 (h4 hq0)⟩, hw', h5⟩, hwq, hpow w h0⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, Defined]
  · simp only [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    simp [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, eval, hkn, hkp, hkq, hkr, kmn, knq, Toolkit.toInt_neg_one]
    rw [show env "c" + env "d" * (t ^ n)⁻¹ = env "c" + env "d" * t ^ (-n) by rw [zpow_neg],
      Toolkit.add_mul_zpow_neg_zpow_flip t (env "c") (env "d") n q h0]
    ring

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.Holds .real :=
  rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.Holds .complex :=
  rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.body
      rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting])
  have hmn : env "mn" = -env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkr] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hr := Toolkit.eq_intCast_of_toInt hkr
  have knpr : I.toInt? (env "n" * (env "p" + env "r")) = some (n * (p + r)) :=
    T _ _ (by rw [hn, hp, hr]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have bflip : ∀ w a b : 𝕜, (w ≠ 0 ∨ n = 0) → a + b * w ^ n ≠ 0 → b + a * (w ^ n)⁻¹ ≠ 0 := by
    intro w a b hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp at h1
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knpr, kmn', Toolkit.toInt_neg_one]
    have hw'' : 0 < n → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwp : n * (p + r) < 0 → w ≠ 0 := fun h => h0.resolve_right (fun hn => by subst hn; simp at h)
    exact ⟨⟨⟨hwp, hw'', fun hp0 => bflip w _ _ h0 (h2 hp0)⟩, hw'', h4⟩, hw'',
      fun hr0 => bflip w _ _ h0 (h5 hr0)⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, Defined]
  · simp only [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, eval, hkn, hkp, hkq, hkr, kmn, kmn', knpr, Toolkit.toInt_neg_one]
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    rw [Toolkit.add_mul_zpow_zpow_flip t (env "a") (env "b") n p h0, Toolkit.add_mul_zpow_zpow_flip t (env "e") (env "f") n r h0]
    simp only [zpow_neg]
    rcases h0 with ht | rfl
    · rw [mul_add, zpow_add₀ ht]; ring
    · simp

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.Holds .real :=
  rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.Holds .complex :=
  rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.5 #39: rewriting as the same integral. -/
theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.body rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.result
      rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule015ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #14: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.conditions rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.body
      rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.result rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.integrals rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have hE' := near hE.self_of_nhds
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_real : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_complex : rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule014ThreeBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi
