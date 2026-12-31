module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule039
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # The balanced affine/quadratic order in reciprocal affine coordinates -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology


/-- The release tests only the balanced order, not nonzero coefficients or exponents. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted",
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads


namespace BalancedAffineQuadratic
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pow := Expr.pow
abbrev inv (e : Expr) := pow e (.int (-1))
abbrev sq (e : Expr) := pow e (.int 2)
abbrev affineBase := add (v "c") (mul (v "d") (v "x"))
abbrev quadraticBase := add (v "a") (mul (v "b") (sq (v "x")))
abbrev g := inv affineBase
abbrev residualAffine := add (.int 1) (mul (mul (.int (-1)) (v "c")) (v "x"))
abbrev residualBase := add (mul (v "a") (sq (v "x")))
  (mul (mul (v "b") (inv (sq (v "d")))) (sq residualAffine))
abbrev residual := pow residualBase (v "p")
abbrev factor := mul (mul (mul (.int (-1)) (inv (v "d"))) (pow affineBase (v "n")))
  (pow (sq affineBase) (add (v "p") (.int 1)))

private def sample (b c n p : ℝ) : String → ℝ := fun k =>
  if k = "b" then b else if k = "c" then c else if k = "n" then n else if k = "p" then p else 1

private theorem source_sample (b c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < c+t ∧ 0 < 1+b*t^2 :=
  ((show ContinuousAt (fun t : ℝ => c+t) 0 by fun_prop).eventually (lt_mem_nhds (by simpa using hc))).and
    ((show ContinuousAt (fun t : ℝ => 1+b*t^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

private theorem p_not_integer : ¬ ∃ j : ℤ, (-5/4 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h1 : (-2 : ℤ) < j := by exact_mod_cast (show (-2 : ℝ) < (j : ℝ) by rw [← hj]; norm_num)
  have h2 : j < (-1 : ℤ) := by exact_mod_cast (show (j : ℝ) < (-1 : ℝ) by rw [← hj]; norm_num)
  omega

/-- The balanced powers contribute only a locally constant sign to the
reciprocal-affine change of variables. -/
theorem balanced_power_eq {z s n p : ℝ} (z0 : z ≠ 0)
    (hz : z ^ n = s * |z| ^ n) (hn : n+2*p+2 = 0) :
    z ^ n * (z^2) ^ (p+1) = s := by
  have hpos : 0 < |z| := abs_pos.2 z0
  have hsq : |z| ^ (2 : ℝ) = z^2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hz, ← hsq, ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos]
  rw [show n+2*(p+1)=0 by linarith, Real.rpow_zero, mul_one]

end BalancedAffineQuadratic

open BalancedAffineQuadratic

local macro "balanced_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, sample, Function.update, Real.sqrt_one, intValue?_eq_some_iff,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers])

/-- Four independent regular witnesses: a negative square-root radicand,
a coincident affine root, a negative new powered base, and the order `n=-1`.
The extra condition `a*b<0` fails only in the first witness; the determinant
vanishes in the second, and is strictly negative in the third. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_independent_result_witnesses_real :
    ∀ _ : Fin 4, ¬ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads .real := by
  intro j h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let b : ℝ := if j = 0 then 1 else -1
  let c : ℝ := if j = 2 then 2 else if j = 3 then 1/2 else 1
  let n : ℝ := if j = 3 then -1 else 1/2
  let p : ℝ := if j = 3 then -1/2 else -5/4
  have hc : 0 < c := by dsimp [c]; split_ifs <;> norm_num
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted) rfl (sample b c n p) 0 ?_ ?_ ?_ (h.2 E hE)
  · fin_cases j <;> balanced_values [b, c, n, p]
  · filter_upwards [source_sample b c hc] with x hx
    balanced_values [b, c, n, p, hx.1, hx.2]
    exact Or.inl (by simpa [b] using hx.2)
  · fin_cases j <;> balanced_values [b, c, n, p, p_not_integer]
    intro k hk _
    exact False.elim (p_not_integer ⟨k, by convert hk using 1; norm_num⟩)

/-- At `x=0` with `a=b=c=d=1`, `n=1/2` and `p=-5/4`, the source is
regular but the printed square root of `-a*b` is undefined over ℝ. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads .real :=
  rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_independent_result_witnesses_real 0

/-- On a regular positive-determinant chart, `n=-4,p=1` makes the Gauss
parameters `(-3,-1;-2)`; the registered head cannot evaluate this tuple. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_at_gauss_pole_not_holds_real :
    ¬ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hm := hE Heads.hypergeometric2F1 (by simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hm
  have hn : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ ([-3, -1, -2, 2/3] : List ℝ) := by
    intro hx
    have hD := (hm _).2.1 hx
    rcases hD with hL | hR
    · norm_num at hL
    · exact hR.2.1 ⟨3, by norm_num⟩
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted) rfl (sample (-1) (1/2) (-4) 1) 0 ?_ ?_ ?_ (h.2 E hE)
  · balanced_values [sample]
  · filter_upwards [source_sample (-1) (1/2) (by norm_num)] with x hx
    balanced_values [hx.1, hx.2]
    exact Or.inl (by rw [abs_lt]; constructor <;> nlinarith [hx.2])
  · balanced_values [hn]

/-- Use `y=1/(c+d*x)`. The residual polynomial is `quadraticBase/(c+d*x)²` in the new
coordinate. Neither the square root of `-ab` nor a Gauss parameter is needed. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate : CalculusRule :=
  {rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted with
    id := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "ByReciprocalAffineCoordinate", shape := .antiderivSubst,
    conditions := .ne (v "d") (.int 0) :: rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.conditions,
    result := mul factor (v "I1"), integrals := [("I1", residual)], substs := [("I1", g)],
    description := "Balanced quadratic power in reciprocal affine coordinates" }


def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate.heads], fun E _ => ?_⟩
  let A := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine A.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(A.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (A.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, v, pow, mul, add, inv, BalancedAffineQuadratic.sq, affineBase, quadraticBase, g, BalancedAffineQuadratic.residual, residualBase, residualAffine, factor] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨d0, hn⟩ := hc
  let Z := fun x : ℝ => c+d*x
  have ht := hF.self_of_nhds.1
  obtain ⟨s, hs⟩ := eventually_rpow_eq_const_mul_abs_rpow
    (q := Z) (p := n) (show ContinuousAt Z t by dsimp [Z]; fun_prop) ht
  refine ⟨-1*d⁻¹*s, fun x => -((Z x)^2)⁻¹*d, ?_⟩
  filter_upwards [hF, hs] with x hx ⟨z0, he⟩
  have hZp : 0 < (Z x)^2 := sq_pos_of_ne_zero z0
  have hpoly : a*(Z x)⁻¹^2 + b*(d^2)⁻¹*(1 + -1*c*(Z x)⁻¹)^2 =
      (a+b*x^2)*((Z x)^2)⁻¹ := by
    dsimp [Z] at z0 ⊢
    field_simp [z0, d0]; ring
  have hZ : HasStrictDerivAt Z d x := by
    simpa [Z] using (((hasStrictDerivAt_id x).const_mul d).const_add c)
  have hrec : HasStrictDerivAt (fun w => (Z w)⁻¹) (-((Z x)^2)⁻¹*d) x :=
    (hasStrictDerivAt_inv z0).comp x hZ
  let B := a*(Z x)⁻¹^2 + b*(d^2)⁻¹*(1 + -1*c*(Z x)⁻¹)^2
  have hB : a+b*x^2 = (Z x)^2*B := by
    dsimp [B]
    rw [hpoly]
    field_simp [z0]
  have hF' := hx.2
  rw [hB] at hF'
  obtain ⟨hR, hpow⟩ := (PositiveFactor.realWithHeads E).pow_mul_of_int_or_pos A.pow A.alg (.inr hZp) hF'
  have hbal : P.pow (Z x) n * P.pow ((Z x)^2) (p+1) = s := balanced_power_eq z0 he hn
  have hsum : P.pow ((Z x)^2) (p+1) = P.pow ((Z x)^2) p * (Z x)^2 :=
    A.pow.pow_add_one p hZp.ne'
  have h1 : P.pow ((Z x)^2) (p+1) * ((Z x)^2)⁻¹ = P.pow ((Z x)^2) p := by
    rw [hsum, mul_assoc, mul_inv_cancel₀ hZp.ne', mul_one]
  refine ⟨⟨by simp [Z, z0], hrec, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hZp.ne')) d0⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact ⟨⟨d0, hx.1⟩, Or.inl hZp⟩
    · change -1*d⁻¹*P.pow (Z x) n*P.pow ((Z x)^2) (p+1) = -1*d⁻¹*s
      rw [mul_assoc, hbal]
  · exact ⟨pow_ne_zero _ d0, hR⟩
  · change P.pow (Z x) n * P.pow (a+b*x^2) p =
      (-1*d⁻¹*s)*(P.pow B p * (-((Z x)^2)⁻¹*d))
    rw [hB, hpow, ← hbal, ← h1]
    field_simp [d0, z0]; ring

/-- For `d=0` the affine power is constant. Keep the quadratic power in the residual. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase : CalculusRule :=
  { rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted with
    id := "integration.rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase"
    shape := .antiderivSubst
    conditions := .eq (v "d") (.int 0) :: rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.conditions
    result := mul (pow (v "c") (v "n")) (v "I1")
    integrals := [("I1", pow quadraticBase (v "p"))]
    substs := [("I1", v "x")]
    description := "Extract the power of the constant affine factor" }

def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase.heads], fun E _ => ?_⟩
  let A := InterpretationLaws.realWithHeads E
  refine A.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(A.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (A.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase,
    rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted,
    rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, v, pow, add, mul, quadraticBase,
    BalancedAffineQuadratic.sq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc.1, zero_mul, add_zero] at hF ⊢
  refine ⟨(PowerExtension.realWithHeads E).pow (env "c") (env "n"), fun _ => 1, ?_⟩
  filter_upwards [hF] with x hx
  exact ⟨⟨hasStrictDerivAt_id x, one_ne_zero⟩, ⟨hx.1, rfl⟩, hx.2, by simp⟩

theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted
      rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads
      [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormWithConstantAffineBase,
       rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffineCoordinate] .real := by
  have hHeads : AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads := by
    simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads,
      rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.hypergeometric2F1]
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hHeads
  refine ⟨by simp, ?_, ⟨E, sample 1 1 (1/2) (-5/4), 0, hE, ?_, ?_⟩, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hv
      exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    balanced_values [sample]
  · simp only [CoverageReading.real]
    filter_upwards [source_sample 1 1 (by norm_num)] with x hx
    balanced_values [hx.1, hx.2]
    exact Or.inl (by simpa only [one_mul] using hx.2)
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "d") ?_ ?_
    · intro env t ht hd
      refine ⟨?_, ht.2⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd
      · exact ht.1 c hc
    · intro env t ht hd
      refine ⟨?_, ht.2⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd
      · exact ht.1 c hc

end OSR.Rubi
