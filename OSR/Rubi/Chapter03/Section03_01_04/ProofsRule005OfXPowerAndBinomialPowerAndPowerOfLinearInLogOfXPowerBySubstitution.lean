module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .eq (.var "r") (.var "n"),
    .ne (.var "n") (.int 0)]
  priority := 19647
  description := "RUBI 3.1.4 #3"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:3" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.body (rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[0]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g2 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  have g4 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[4]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g4
  have g5 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[5]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g5
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hq] at H
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have eM : env "m"=((kn-1:ℤ):ℝ) := by rw [g0,g4,en]; push_cast; ring
  have hm := (intValue?_eq_some_iff _ _).mpr eM
  have kpp : 0 < kp := by rw [ep] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Defined,eval,FieldInterpretation.real,g4,hn,hp,hq,hm] at ht
  have t0 : t ≠ 0 := by
    intro hz; subst t
    have nn : kn ≠ 0 := by intro h; simp [h] at en; contradiction
    simp [zero_zpow kn nn] at ht
  have df : kn-1<0 → env "f"≠0 := by
    intro h hz; simp [hz] at ht; omega
  have lpos : 0 < env "c"*t^kn := by tauto
  have nl : ∀ᶠ u in 𝓝 (t^kn), 0 < env "c"*u :=
    (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds lpos)
  have nq : kq<0 → ∀ᶠ u in 𝓝 (t^kn), env "d"+env "e"*u≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "d"+env "e"*t^kn≠0 by tauto)
  have ng : ∀ᶠ w in 𝓝 t, w≠0 := continuousAt_id.eventually_ne t0
  have du := hasDerivAt_zpow kn t (Or.inl t0)
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,g4,im,hm,hn,hp,hq]
  refine ⟨⟨fun h => df (by omega),g5⟩, fun _ => ng, ⟨nq,nl,fun h => by omega⟩, _,du, ?_⟩
  rw [mul_zpow, ←en]
  generalize env "f"^(kn-1) = A
  generalize t^(kn-1) = B
  generalize (env "d"+env "e"*t^kn)^kq = D
  generalize (env "a"+env "b"*Real.log (env "c"*t^kn))^kp = L
  field_simp [g5]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05 with non-degeneracy conditions (numerically checked) -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .eq (.var "r") (.var "n"),
    .ne (.var "n") (.int 0)]
  priority := 19325
  description := "RUBI 3.1.5 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:4" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The two RUBI section entries have definitionally identical OSR statements. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.Holds .real := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #3: rewriting as another integral. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.body rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.result
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.integrals rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

omit [CharZero 𝕜] in
/-- 3.1.5 #4: rewriting as another integral. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.integrals rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents
