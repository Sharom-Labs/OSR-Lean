module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EulerShift
import OSR.Toolkit.LocalSubstitution

@[expose] public section

/-!
# Rubi section 1.4.3: Euler's substitution with a linear term

Rules with `y = d + e x + f √(a + b x + c x²)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 1.3.3 #9, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_of_laws_quadraticRadicandNonzeroLaw {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) 
    {cs : List Condition} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedWithPowers I P ρ F → TermIsDefined I P ρ rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F = exprValue I P ρ rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.body)
    (h : ∀ env t, AllConditionsHold I P env cs → (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "f" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, -2 * env "d" * env "e" + env "b" * env "f" ^ 2 + 2 * env "e" * (env "d" + env "e" * v + env "f" * I.root (env "a" + env "b" * v + env "c" * v ^ 2) 2) ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" cs F rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.result rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.integrals rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hW hF ⊢
  obtain ⟨he, f0⟩ := hc
  refine ⟨2,
    fun v => (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) * (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, L.euler_shift_of_derivative_factor_ne_zero E (d := d) he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.1.1, hw⟩)] with v ⟨⟨h1, h2⟩, h3⟩ ⟨_, r0, W0, k, hd⟩
  rw [k]
  refine ⟨⟨h1, hd, mul_ne_zero W0 (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0))⟩, rfl, ⟨⟨h2, h3⟩, pow_ne_zero 2 W0⟩, ?_⟩
  generalize -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) = W at W0 ⊢
  generalize I.root (a + b * v + c * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.conditions rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.body rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.result rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.integrals rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.substs := by
  refine rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_of_laws_quadraticRadicandNonzeroLaw L E (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env t hc hF => ?_
  simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨he, f0, D0⟩ := hc
  exact ⟨⟨he, f0⟩, (L.eventually_hasStrictDerivAt_euler_substitution E (d := d) D0 he f0 (hF.mono fun v h => h.1.1)).mono fun v h => h.2.2.1⟩

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_real : rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_complex : rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex .complex

/-- RUBI 1.3.3 #10, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws_quadraticRadicandNonzeroLaw {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) 
    {cs : List Condition} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedWithPowers I P ρ F → TermIsDefined I P ρ rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F = exprValue I P ρ rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.body)
    (h : ∀ env t, AllConditionsHold I P env cs → (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, env "e" * v + env "f" * I.root (env "a" + env "c" * v ^ 2) 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" cs F rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "p" = p at hc hW hF ⊢
  obtain ⟨he, f0, c0⟩ := hc
  obtain ⟨e0, hE⟩ := L.euler_even_of_substitution_ne_zero E c0 he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.1.1, hw⟩)
  refine ⟨1 * (2 * e)⁻¹,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨⟨h1, h2⟩, h3⟩ ⟨_, r0, y0, k, _, hd⟩
  have k1 : d ^ 2 + a * f ^ 2 + -1 * 2 * d * (d + e * v + f * I.root (a + c * v ^ 2) 2) +
      (d + e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) := by linear_combination k
  have k2 : d + -1 * (d + e * v + f * I.root (a + c * v ^ 2) 2) = -(e * v + f * I.root (a + c * v ^ 2) 2) := by ring
  rw [k1, k2]
  refine ⟨⟨h1, (hd.const_add d).congr_of_eventuallyEq (.of_forall fun w => by ring),
    mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨mul_ne_zero two_ne_zero e0, rfl⟩, ⟨⟨h2, h3⟩, pow_ne_zero 2 (neg_ne_zero.2 y0)⟩, ?_⟩
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  generalize I.root (a + c * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.body rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws_quadraticRadicandNonzeroLaw L E (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env t hc hF => ?_
  simp only [rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨he, f0, a0, c0⟩ := hc
  exact ⟨⟨he, f0, c0⟩, ((L.eventually_hasStrictDerivAt_euler_substitution_even E a0 c0 he f0 (hF.mono fun v h => h.1.1)).2).mono fun v h => h.2.2.1⟩

theorem rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule017PowerOfBinomialInSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, ⟨k, hk⟩, f0, c0⟩ := hc
  obtain ⟨e0, hE⟩ := L.euler_even_of_substitution_ne_zero E c0 he f0 (hF.mono fun v h => ⟨h.2.1, L.pow.ne_zero _ _ h.2.2⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  have m1 : m + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rw [hk]
  obtain ⟨a1, a2⟩ := hz (u := 2) (k + 1) m1 two_ne_zero
  obtain ⟨b1, b2⟩ := hz (u := e) (k + 1) m1 e0
  rw [a2, b2]
  refine ⟨1 * (2 ^ (k + 1) * e ^ (k + 1))⁻¹,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨h1, h2, h3⟩ ⟨_, r0, y0, k1, k2, hd⟩
  have k3 : -1 * a * f ^ 2 * h + 2 * e * g * (e * v + f * I.root (a + c * v ^ 2) 2) +
      h * (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * e * (e * v + f * I.root (a + c * v ^ 2) 2) * (g + h * v) := by linear_combination h * k2
  have g0 := L.pow.ne_zero _ _ h1
  obtain ⟨c1, c2⟩ := hz (u := 2 * e * (e * v + f * I.root (a + c * v ^ 2) 2) * (g + h * v)) k hk
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e0) y0) g0)
  have d1 := (hz (u := g + h * v) k hk g0).2
  have p1 := L.pow.defined_of_eq_add_int (q := n + -1 * m + -1 * 2) (-k - 2) h3 (by rw [hk]; push_cast; ring)
  have p2 := L.pow.pow_eq_pow_mul_zpow (p := n) (q := n + -1 * m + -1 * 2) (-k - 2) y0 (by rw [hk]; push_cast; ring)
  rw [k3, c2, d1, p2, k1]
  refine ⟨⟨h2, hd, mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨a1, b1⟩, mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ e0)⟩, rfl⟩, ⟨.inr p1, c1⟩, ?_⟩
  generalize P.pow (e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  rw [mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ two_ne_zero, zpow_add_one₀ e0, zpow_sub₀ y0, zpow_neg]
  have q1 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  have q2 := zpow_ne_zero k e0
  have q3 := zpow_ne_zero k y0
  generalize (2 : 𝕜) ^ k = A at q1 ⊢; generalize e ^ k = B at q2 ⊢; generalize Y ^ k = C at q3 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule019LinearPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (E : QuadraticRadicandNonzeroLaw I) (T : PowersOfRoots I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "i" = i, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨he, hi, ⟨j, rfl⟩, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1.2
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    rw [z, g0]; ring
  obtain ⟨e0, hE⟩ := L.euler_even_of_substitution_ne_zero E c0 he f0 (hF.mono fun v h => ⟨h.2.1, L.pow.ne_zero _ _ h.2.2⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  obtain ⟨b1, b2⟩ := hz (u := 2) (r := 2 * m + j + 1) (k + j + 1) (by push_cast; rw [hk]) two_ne_zero
  obtain ⟨b3, b4⟩ := hz (u := e) (r := j + 1) (j + 1) (by push_cast; rfl) e0
  rw [a2, b2, b4]
  refine ⟨1 * (2 ^ (k + j + 1) * e ^ (j + 1) * f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨⟨h0, h1⟩, h2, h3⟩ ⟨sq, r0, y0, k1, k2, hd⟩
  have s1 : g + i * v ^ 2 = i * c⁻¹ * (a + c * v ^ 2) := by
    field_simp; linear_combination hi
  have hM : P.pow (g + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  have v0 := L.pow.ne_zero _ _ h0
  obtain ⟨c1, c2⟩ := hz (u := 2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2))
    (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0) y0)
  obtain ⟨d1, d2⟩ := hz (u := 2 * e * v * (e * v + f * I.root (a + c * v ^ 2) 2)) (r := j) j rfl
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e0) v0) y0)
  have p1 := L.pow.defined_of_eq_add_int (q := n + -1 * 2 * m + -1 * j + -1 * 2) (-k - j - 2) h3 (by push_cast; linear_combination -hk)
  have p2 := L.pow.pow_eq_pow_mul_zpow (p := n) (q := n + -1 * 2 * m + -1 * j + -1 * 2) (-k - j - 2) y0 (by push_cast; linear_combination -hk)
  rw [k1, k2, hM, c2, d2, p2, L.pow.pow_int]
  refine ⟨⟨h2, hd, mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨⟨⟨.inr b1, b3⟩, .inr a1⟩, mul_ne_zero (mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ e0)) (zpow_ne_zero _ f0)⟩, c0, M1⟩, rfl⟩,
    ⟨⟨.inr p1, d1⟩, .inr c1⟩, ?_⟩
  generalize P.pow (e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  have t0 := two_ne_zero (α := 𝕜)
  rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ y0,
    zpow_add_one₀ e0, zpow_sub₀ y0, zpow_sub₀ y0, zpow_neg, zpow_add_one₀ t0, zpow_add_one₀ t0, zpow_add₀ t0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k y0
  have q3 := zpow_ne_zero k t0
  have q4 := zpow_ne_zero j t0
  have q5 := zpow_ne_zero j e0
  have q6 := zpow_ne_zero j y0
  generalize f ^ k = A at q1 ⊢; generalize Y ^ k = B at q2 ⊢; generalize (2 : 𝕜) ^ k = C at q3 ⊢
  generalize (2 : 𝕜) ^ j = D at q4 ⊢; generalize e ^ j = F at q5 ⊢; generalize Y ^ j = G at q6 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real InterpretationLawsNearPoint.real .real (.realWithHeads FieldInterpretation.real.ext)

theorem rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule020XPowerTimesQuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex InterpretationLawsNearPoint.complex .complex (.complexWithHeads FieldInterpretation.complex.ext)

/-- RUBI 1.3.3 #14, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_of_laws_interpretationLawsNearPoint {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (E : QuadraticRadicandNonzeroLaw I) (T : PowersOfRoots I P) 
    {cs : List Condition} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedWithPowers I P ρ F → TermIsDefined I P ρ rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F = exprValue I P ρ rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.body)
    (h : ∀ env t, AllConditionsHold I P env cs → (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "c" * env "g" + -1 * env "a" * env "i" = 0 ∧ env "c" * env "h" + -1 * env "b" * env "i" = 0 ∧ (∃ k : ℤ, 2 * env "m" = k) ∧ ((∃ k : ℤ, env "m" = k) ∨ (env "c" ≠ 0 ∧ I.lt 0 (env "i" * (env "c")⁻¹))) ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, -2 * env "d" * env "e" + env "b" * env "f" ^ 2 + 2 * env "e" * (env "d" + env "e" * v + env "f" * I.root (env "a" + env "b" * v + env "c" * v ^ 2) 2) ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" cs F rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.result rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.integrals rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "m" = m at hc hW hF ⊢
  obtain ⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi hh
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    have h0 : h = 0 := (mul_eq_zero.1 (by linear_combination hh : c * h = 0)).resolve_left c0
    rw [z, g0, h0]; ring
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  rw [a2]
  refine ⟨2 * (f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) * (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, L.euler_shift_of_derivative_factor_ne_zero E (d := d) he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.2.1, hw⟩)] with v ⟨h1, h2, h3⟩ ⟨sq, r0, W0, k1, hd⟩
  have s1 : g + h * v + i * v ^ 2 = i * c⁻¹ * (a + b * v + c * v ^ 2) := by
    field_simp; linear_combination hi + v * hh
  have hM : P.pow (g + h * v + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + b * v + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  obtain ⟨b1, b2⟩ := hz (u := f * I.root (a + b * v + c * v ^ 2) 2 *
      (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2))) (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk])
    (mul_ne_zero (mul_ne_zero f0 r0) W0)
  obtain ⟨c1, c2⟩ := hz (u := -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2))
    (r := 2 * (m + 1)) (k + 2) (by push_cast; linear_combination hk) W0
  rw [k1, hM, b2, c2]
  refine ⟨⟨h2, hd, mul_ne_zero W0 (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0))⟩,
    ⟨⟨⟨.inr a1, zpow_ne_zero _ f0⟩, c0, M1⟩, rfl⟩, ⟨⟨h3, .inr b1⟩, .inr c1, zpow_ne_zero _ W0⟩, ?_⟩
  generalize -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) = W at W0 ⊢
  rw [mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ W0, zpow_add₀ W0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k W0
  generalize f ^ k = A at q1 ⊢; generalize W ^ k = B at q2 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (E : QuadraticRadicandNonzeroLaw I) (T : PowersOfRoots I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.conditions rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.body rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.result rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.integrals rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.substs := by
  refine rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_of_laws_interpretationLawsNearPoint L O E T (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env t hc hF => ?_
  simp only [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0, D0⟩ := hc
  exact ⟨⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0⟩, (L.eventually_hasStrictDerivAt_euler_substitution E (d := d) D0 he f0 (hF.mono fun v h => h.2.1)).mono fun v h => h.2.2.1⟩

theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_real : rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real InterpretationLawsNearPoint.real .real (.realWithHeads FieldInterpretation.real.ext)

theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_complex : rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex InterpretationLawsNearPoint.complex .complex (.complexWithHeads FieldInterpretation.complex.ext)

/-- RUBI 1.3.3 #15, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws_interpretationLawsNearPoint {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (E : QuadraticRadicandNonzeroLaw I) (T : PowersOfRoots I P) 
    {cs : List Condition} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedWithPowers I P ρ F → TermIsDefined I P ρ rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F = exprValue I P ρ rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body)
    (h : ∀ env t, AllConditionsHold I P env cs → (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "c" * env "g" + -1 * env "a" * env "i" = 0 ∧ (∃ k : ℤ, 2 * env "m" = k) ∧ ((∃ k : ℤ, env "m" = k) ∨ (env "c" ≠ 0 ∧ I.lt 0 (env "i" * (env "c")⁻¹))) ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, env "e" * v + env "f" * I.root (env "a" + env "c" * v ^ 2) 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" cs F rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hW hF ⊢
  obtain ⟨he, hi, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    rw [z, g0]; ring
  obtain ⟨e0, hE⟩ := L.euler_even_of_substitution_ne_zero E c0 he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.2.1, hw⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  obtain ⟨b1, b2⟩ := hz (u := 2) (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) two_ne_zero
  rw [a2, b2]
  refine ⟨1 * (2 ^ (k + 1) * e * f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨h1, h2, h3⟩ ⟨sq, r0, y0, k1, k2, hd⟩
  have s1 : g + i * v ^ 2 = i * c⁻¹ * (a + c * v ^ 2) := by
    field_simp; linear_combination hi
  have hM : P.pow (g + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  have e1 : d ^ 2 + a * f ^ 2 + -1 * 2 * d * (d + e * v + f * I.root (a + c * v ^ 2) 2) +
      (d + e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) := by linear_combination k1
  have e2 : -1 * d + (d + e * v + f * I.root (a + c * v ^ 2) 2) = e * v + f * I.root (a + c * v ^ 2) 2 := by ring
  obtain ⟨c1, c2⟩ := hz (u := 2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2))
    (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0) y0)
  obtain ⟨d1, d2⟩ := hz (u := e * v + f * I.root (a + c * v ^ 2) 2)
    (r := 2 * (m + 1)) (k + 2) (by push_cast; linear_combination hk) y0
  rw [e1, e2, hM, c2, d2]
  refine ⟨⟨h2, (hd.const_add d).congr_of_eventuallyEq (.of_forall fun w => by ring),
    mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨⟨.inr b1, .inr a1⟩, mul_ne_zero (mul_ne_zero (zpow_ne_zero _ two_ne_zero) e0) (zpow_ne_zero _ f0)⟩, c0, M1⟩, rfl⟩,
    ⟨⟨h3, .inr c1⟩, .inr d1, zpow_ne_zero _ y0⟩, ?_⟩
  generalize P.pow (d + e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  rw [mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ y0, zpow_add₀ y0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k y0
  have q3 := zpow_ne_zero (k + 1) (two_ne_zero (α := 𝕜))
  generalize f ^ k = A at q1 ⊢; generalize Y ^ k = B at q2 ⊢; generalize (2 : 𝕜) ^ (k + 1) = C at q3 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (E : QuadraticRadicandNonzeroLaw I) (T : PowersOfRoots I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.body rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.result rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws_interpretationLawsNearPoint L O E T (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env t hc hF => ?_
  simp only [rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, hi, ⟨k, hk⟩, hm, f0, a0, c0⟩ := hc
  exact ⟨⟨he, hi, ⟨k, hk⟩, hm, f0, c0⟩, ((L.eventually_hasStrictDerivAt_euler_substitution_even E a0 c0 he f0 (hF.mono fun v h => h.2.1)).2).mono fun v h => h.2.2.1⟩

theorem rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real InterpretationLawsNearPoint.real .real (.realWithHeads FieldInterpretation.real.ext)

theorem rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule022QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex InterpretationLawsNearPoint.complex .complex (.complexWithHeads FieldInterpretation.complex.ext)

end OSR.Rubi
