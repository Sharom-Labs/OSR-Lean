module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To118
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Merge two proportional affine powers on the domain of the original integrand

Choose the base supporting both exponents; retain the powered quotient as a factor. Its derivative
vanishes by the determinant equation, including when both affine functions are constant.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ProportionalAffinePowers

abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (u : Expr) := Expr.pow u (.int (-1))
abbrev affine (a b : String) := add (v a) (mul (v b) (v "x"))
abbrev firstAffine := affine "d" "e"
abbrev secondAffine := affine "f" "g"
abbrev quadratic := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (.int 2)))

def factor (u w j : Expr) := mul (.pow w j) (inv (.pow u j))
def residual (u : Expr) := mul (.pow u (add (v "m") (v "n"))) (.pow quadratic (v "p"))

def dependent : Condition := .eq (add (mul (v "e") (v "f")) (mul (mul (.int (-1)) (v "d")) (v "g"))) (.int 0)

private def CanMerge {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u m n : 𝕜, P.powDefined u m → ((¬∃ j : ℤ, m = j) ∨ (∃ j : ℤ, n = j)) →
    P.powDefined u n ∧ P.powDefined u (m+n) ∧ P.pow u (m+n) = P.pow u m * P.pow u n

private theorem merge_real : CanMerge .real .real := by
  intro u m n hm H
  have hn : PowerExtension.real.powDefined u n := by
    rcases H with h | ⟨j, rfl⟩
    · exact .inl (hm.resolve_right (fun hj => h hj.2))
    · exact InterpretationLaws.real.pow.int_defined _ _ (InterpretationLaws.real.pow.ne_zero _ _ hm)
  exact ⟨hn, rpow_add_of_defined hm hn⟩

private theorem merge_complex : CanMerge .complex .complex := by
  intro u m n hm H
  have h0 := InterpretationLaws.complex.pow.ne_zero _ _ hm
  have hn : PowerExtension.complex.powDefined u n := by
    rcases H with h | ⟨j, rfl⟩
    · exact .inl (hm.resolve_right (fun hj => h hj.2))
    · exact InterpretationLaws.complex.pow.int_defined _ _ h0
  refine ⟨hn, ?_, Complex.cpow_add _ _ h0⟩
  rcases hm with h | ⟨-, j, rfl⟩
  · exact .inl h
  rcases hn with h | ⟨-, k, rfl⟩
  · exact .inl h
  exact .inr ⟨h0, j+k, by push_cast; rfl⟩

private theorem factor_eventually_eq {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {d e f g n t : 𝕜} (hdet : e*f = d*g)
    (h : ∀ᶠ x in 𝓝 t, P.powDefined (d + e*x) n ∧ P.powDefined (f + g*x) n) :
    ∀ᶠ x in 𝓝 t, P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹ =
      P.pow (f + g*t) n * (P.pow (d + e*t) n)⁻¹ := by
  refine eventually_const_of_hasDerivAt_zero (κ := fun x => P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹) ?_
  filter_upwards [h] with x hx
  have hu : HasStrictDerivAt (fun y => d + e*y) e x := by
    simpa using ((hasStrictDerivAt_id x).const_mul e).const_add d
  have hv : HasStrictDerivAt (fun y => f + g*y) g x := by
    simpa using ((hasStrictDerivAt_id x).const_mul g).const_add f
  have hu' := (hasStrictDerivAt_powerExtension_comp L.pow hu hx.1).hasDerivAt
  have hv' := (hasStrictDerivAt_powerExtension_comp L.pow hv hx.2).hasDerivAt
  have hU := L.pow.ne_zero _ _ hx.1
  have hV := L.pow.ne_zero _ _ hx.2
  have hP := L.alg.ne_zero _ _ hx.1
  refine (hv'.fun_mul (hu'.fun_inv hP)).congr_deriv ?_
  have hlin : e*(f + g*x) = g*(d + e*x) := by linear_combination hdet
  generalize P.pow (d + e*x) n = A at hP ⊢
  generalize P.pow (f + g*x) n = B
  generalize d + e*x = a at hlin hU ⊢
  generalize f + g*x = b at hlin hV ⊢
  field_simp
  linear_combination -(n * B) * hlin

private theorem merge_factor {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (M : CanMerge I P) {d e f g m n t : 𝕜}
    (hdet : e*f = d*g) (hchoice : (¬∃ j : ℤ, m = j) ∨ (∃ j : ℤ, n = j))
    (hu : P.powDefined (d + e*t) m) (hv : P.powDefined (f + g*t) n) :
    ∃ K, ∀ᶠ x in 𝓝 t, ∀ q : 𝕜, P.powDefined (d + e*x) m → P.powDefined (f + g*x) n →
      P.powDefined (d + e*x) (m+n) ∧ P.powDefined (d + e*x) n ∧ P.pow (d + e*x) n ≠ 0 ∧
      P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹ = K ∧
      K * (P.pow (d + e*x) (m+n) * q) = P.pow (d + e*x) m * P.pow (f + g*x) n * q := by
  have hA : Continuous fun x : 𝕜 => d + e*x := by fun_prop
  have hB : Continuous fun x : 𝕜 => f + g*x := by fun_prop
  have hAu := hA.continuousAt.eventually (L.pow.defined_nhds _ _ (M _ _ _ hu hchoice).1)
  have hBv := hB.continuousAt.eventually (L.pow.defined_nhds _ _ hv)
  refine ⟨P.pow (f + g*t) n * (P.pow (d + e*t) n)⁻¹, (factor_eventually_eq L hdet (hAu.and hBv)).mono fun x hx q hx₁ _ => ?_⟩
  obtain ⟨hd, hm, he⟩ := M _ _ _ hx₁ hchoice
  have hn := L.alg.ne_zero _ _ hd
  refine ⟨hm, hd, hn, hx, ?_⟩
  rw [← hx, he]
  generalize P.pow (d + e*x) n = N at hn ⊢
  field_simp

private def rewrite (forward : Bool) : CalculusRule :=
  { rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting with
    result := mul (if forward then factor firstAffine secondAffine (v "n") else factor secondAffine firstAffine (v "m")) (v "I1")
    integrals := [("I1", residual (if forward then firstAffine else secondAffine))]
    conditions := [dependent, if forward then .nint (v "m") else .int (v "m")] }

private theorem rewrite_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (M : CanMerge I P) (forward : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite forward).conditions (rewrite forward).body
      (rewrite forward).result (rewrite forward).integrals := by
  cases forward
  · refine L.reduction_holds_of_factor_values (by decide) fun env hc t hF => ?_
    simp only [rewrite, dependent, factor, residual, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or] at ⊢
    have hdet : env "g" * env "d" = env "f" * env "e" := by linear_combination -hc.1
    obtain ⟨K, hK⟩ := merge_factor L M hdet (.inr hc.2) hF.1.2 hF.1.1
    refine ⟨K, hK.mono fun x hx h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx (P.pow (env "a" + env "b" * x + env "c" * x ^ 2) (env "p")) h.1.2 h.1.1
    rw [add_comm (env "m") (env "n")]
    exact ⟨⟨h1, h.2⟩, ⟨h.1.1, h2, h3⟩, h4, by rw [mul_comm (P.pow (env "d" + env "e" * x) (env "m"))]; exact h5⟩
  · refine L.reduction_holds_of_factor_values (by decide) fun env hc t hF => ?_
    simp only [rewrite, dependent, factor, residual, ite_true,
      rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or] at ⊢
    have hdet : env "e" * env "f" = env "d" * env "g" := by linear_combination hc.1
    obtain ⟨K, hK⟩ := merge_factor L M hdet (.inl hc.2) hF.1.1 hF.1.2
    refine ⟨K, hK.mono fun x hx h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx _ h.1.1 h.1.2
    exact ⟨⟨h1, h.2⟩, ⟨h.1.2, h2, h3⟩, h4, h5⟩

end ProportionalAffinePowers

open ProportionalAffinePowers

/-- Merge the affine powers on the first base, retaining the locally constant quotient. -/
def rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase : CalculusRule where
  id := "integration.rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:79"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := mul (factor firstAffine secondAffine (v "n")) (v "I1")
  integrals := [("I1", residual firstAffine)]
  independent := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .nint (.var "m")]
  priority := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.3 #79: merge proportional powers on the first base"
  provenance := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.provenance

theorem rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase_holds_real : rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real merge_real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" ∨ k = "a" then 1 else if k = "f" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.body := by
  norm_num [rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase, rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  intro j h
  have hj : (1 : ℝ) = (j : ℝ) * 2 := by linear_combination 2*h
  have hj' : (1 : ℤ) = j * 2 := by exact_mod_cast hj
  omega

theorem rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase_holds_complex : rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.HoldsForAllExponents .complex :=
  rewrite_holds InterpretationLaws.complex merge_complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" ∨ k = "a" then 1 else if k = "f" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase.body := by
  norm_num [rubi01_02_01_03Rule001MergeProportionalPowersOnFirstBase, rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  intro j h
  have hj : (1 : ℂ) = (j : ℂ) * 2 := by linear_combination 2*h
  have hj' : (1 : ℤ) = j * 2 := by exact_mod_cast hj
  omega


/-- Merge the affine powers on the second base, retaining the locally constant quotient. -/
def rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase : CalculusRule where
  id := "integration.rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:79"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := mul (factor secondAffine firstAffine (v "m")) (v "I1")
  integrals := [("I1", residual secondAffine)]
  independent := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .int (.var "m")]
  priority := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.3 #79: merge proportional powers on the second base"
  provenance := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.provenance

theorem rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase_holds_real : rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real merge_real false

example :
    let env : String → ℝ := fun k => if k = "n" then 1/2 else if k = "d" then -1 else if k = "f" ∨ k = "m" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.body := by
  norm_num [rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase, rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase_holds_complex : rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.HoldsForAllExponents .complex :=
  rewrite_holds InterpretationLaws.complex merge_complex false

example :
    let env : String → ℂ := fun k => if k = "n" then 1/2 else if k = "d" then -1 else if k = "f" ∨ k = "m" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase.body := by
  norm_num [rubi01_02_01_03Rule001MergeProportionalPowersOnSecondBase, rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
