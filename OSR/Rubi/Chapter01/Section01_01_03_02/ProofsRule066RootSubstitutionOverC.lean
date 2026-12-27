module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules019To022OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules027To030OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules031To059OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules061To080OfXPower -- shake: keep (proof discovery)
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# A power of `c x` times two binomial powers over ℂ

The substitution of the root `y = x^(1/k)` takes out the factor `(c x)^m/x^m`, which is constant off the branch cuts. The printed rule
substitutes `y = (c x)^(1/k)` and replaces `x^n` by `y^(k n)/c^n`, which has the other sign for some `x` if `n` is half an odd integer.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Off the branch cut, the `k`-th root stays off the cut and its powers are powers of the variable. -/
private theorem root_coordinate {v : ℂ} (hv : v ∈ Complex.slitPlane) {k : ℕ} (hk : 0 < k) :
    v ^ ((k : ℂ)⁻¹) ∈ Complex.slitPlane ∧ ∀ s : ℂ, (v ^ ((k : ℂ)⁻¹)) ^ (k * s) = v ^ s := by
  have v0 := Complex.slitPlane_ne_zero hv
  have k0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := Complex.arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 hv |>.imp le_of_lt id)
  have hb := Complex.neg_pi_lt_arg v
  have him : (Complex.log v * (k : ℂ)⁻¹).im = v.arg / k := by
    rw [show (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im, div_eq_mul_inv]
  have h1 : v.arg / k < Real.pi := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have h2 : -Real.pi < v.arg / k := by rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hlog : Complex.log (v ^ ((k : ℂ)⁻¹)) = Complex.log v * (k : ℂ)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero v0, Complex.log_exp (by rw [him]; exact h2) (by rw [him]; exact h1.le)]
  have y0 : v ^ ((k : ℂ)⁻¹) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero v0]; exact Complex.exp_ne_zero _
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, y0⟩, fun s => ?_⟩
  · rw [← Complex.log_im, hlog, him]; exact h1.ne
  · rw [Complex.cpow_def_of_ne_zero y0, hlog, Complex.cpow_def_of_ne_zero v0]
    congr 1
    field_simp

private theorem denominator_head {E : HeadInterpretation ℂ} (D : E.GivesMeaning ⟨"rubi1", "Denominator"⟩ (Heads.unaryRationalHeadMeaning fun q => q.den)) (q : ℚ) :
    E.head ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] = q.den ∧ E.headDefined ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] := by
  obtain ⟨h₁, h₂⟩ := D [(q : ℂ)]
  exact ⟨by rw [h₁]; simp [Heads.ratValue?_cast], h₂.2 ⟨q, rfl⟩⟩

/-- RUBI 1.1.3.2 #66 with the substitution `y = x^(1/k)` and the factor `(c x)^m/x^m`, which is constant away from the branch cuts of `x`
and `c x`. -/
def rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected : CalculusRule := { rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.id ++ "AwayFromBranchCutsCorrected"
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #66, with y = x^(1/k) and the factor (c x)^m/x^m, away from the branch cut of x" }

/-- The heads `rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- Instance: `m = n = p = 1/2`, `c = a1 = b1 = b2 = 1`, `a2 = -1`, at `x = 1 + i`. -/
theorem rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected.heads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected.heads, Heads.denominator]) ?_ ?_
  · intro E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    read_rule
    exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩
  · intro E hE
    have L := InterpretationLaws.complexWithHeads E
    have D := denominator_head (hE Heads.denominator (by simp [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected.heads]) _ rfl)
    refine L.substitution_holds_with_locally_constant_factor _ (by decide)
      (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_)
      fun env hc t hF => ?_
    · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp only [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionAwayFromBranchCutsCorrected, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
    obtain ⟨-, -, -, ⟨q, rfl⟩, -, c0, -⟩ := hc
    have hP : ∀ a b : ℂ, (PowerExtension.complexWithHeads E).pow a b = a ^ b := fun _ _ => rfl
    have hPd : ∀ {a : ℂ} (b : ℂ), a ∈ Complex.slitPlane → (PowerExtension.complexWithHeads E).powDefined a b := fun _ h => .inl h
    obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E (u := fun v => c * v) (v := fun v => v) (m := (q : ℂ)) continuousAt_id c0
      (hF.mono fun v h => ⟨rfl, h.1.1.1, h.2⟩)
    have k0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    refine ⟨ω * q.den, fun v => (q.den : ℂ)⁻¹ * v ^ ((q.den : ℂ)⁻¹ - 1), ?_⟩
    filter_upwards [hF, hω] with v ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, hv⟩ ⟨v0, w1, w2⟩
    obtain ⟨y1, y2⟩ := root_coordinate hv q.den_pos
    have y0 := Complex.slitPlane_ne_zero y1
    have m0 : v ^ (q : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, v0]
    have eD := (D q).1
    have dD := (D q).2
    simp only [show (FieldInterpretation.complex.withHeadInterpretation E).ext = E from rfl, eD, one_mul, hP, y2] at h3 h5 w2 ⊢
    refine ⟨⟨⟨⟨dD, k0⟩, .inr (hPd _ hv)⟩, ?_, mul_ne_zero (inv_ne_zero k0) (by simp [Complex.cpow_eq_zero_iff, v0])⟩,
      ⟨⟨⟨h1, w1, m0⟩, dD⟩, by rw [w2, mul_assoc ω, mul_inv_cancel₀ m0, mul_one]⟩,
      ⟨⟨⟨dD, .inr (hPd _ y1)⟩, ⟨dD, .inr (hPd _ y1)⟩, h3⟩, ⟨dD, .inr (hPd _ y1)⟩, h5⟩, ?_⟩
    · exact Complex.hasStrictDerivAt_cpow_const hv
    · rw [w2, Complex.cpow_add _ _ y0, y2, Complex.cpow_add _ _ v0, Complex.cpow_one, Complex.cpow_sub _ _ v0, Complex.cpow_one,
        show (-1 * 1 : ℂ) = -1 by ring, Complex.cpow_neg_one]
      generalize v ^ ((q.den : ℂ)⁻¹) = Y at *
      field_simp

/-- The printed rule fails over ℂ at `n = m = p = 1/2`, `c = -3 + 4 i`, `a1 = 1`, `a2 = -1`, and `b1 = b2 = 2 (1 - 2 i)/5`, at `x = -3 + 4 i`:
there `x^n = 1 + 2 i` and the bases of the integrand are 3 and 1, but `(c x)^n/c^n = -(1 + 2 i)`, and the residual integrand has the bases
-1 and -3, on the cut of the square root. -/
theorem rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have D := hE Heads.denominator (by simp [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl
  have K := PowerDerivativeLaws.complexWithHeads E
  let env : String → ℂ := fun s => if s = "c" then -3 + 4 * Complex.I else if s = "b1" ∨ s = "b2" then 2 * (1 - 2 * Complex.I) / 5 else
    if s = "m" ∨ s = "n" ∨ s = "p" then 2⁻¹ else if s = "a2" then -1 else 1
  have hd : E.head ⟨"rubi1", "Denominator"⟩ [2⁻¹] = 2 ∧ E.headDefined ⟨"rubi1", "Denominator"⟩ [2⁻¹] := by
    simpa using denominator_head D 2⁻¹
  have r1 : (-3 + 4 * Complex.I) ^ (2⁻¹ : ℂ) = 1 + 2 * Complex.I := by
    rw [show -3 + 4 * Complex.I = (1 + 2 * Complex.I) ^ 2 by linear_combination (-4) * Complex.I_sq]
    exact Complex.sq_cpow_two_inv (by simp)
  have r2 : ((-3 + 4 * Complex.I) * (-3 + 4 * Complex.I)) ^ (2⁻¹ : ℂ) = 3 - 4 * Complex.I := by
    rw [show (-3 + 4 * Complex.I) * (-3 + 4 * Complex.I) = (3 - 4 * Complex.I) ^ 2 by ring]
    exact Complex.sq_cpow_two_inv (by simp)
  have half : ¬∃ k : ℤ, (2⁻¹ : ℂ) = k := fun ⟨k, hk⟩ => by
    have h2 : (1 : ℂ) = 2 * (k : ℂ) := by rw [← hk]; norm_num
    have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  have hx : -3 + 4 * Complex.I ∈ Complex.slitPlane := .inr (by simp)
  have ec : env "c" = -3 + 4 * Complex.I := by simp [env]
  have eb : env "b1" = 2 * (1 - 2 * Complex.I) / 5 ∧ env "b2" = 2 * (1 - 2 * Complex.I) / 5 := by simp [env]
  have ea : env "a1" = 1 ∧ env "a2" = -1 := by simp [env]
  have em : env "m" = 2⁻¹ ∧ env "n" = 2⁻¹ ∧ env "p" = 2⁻¹ := by simp [env]
  have hP : ∀ a b : ℂ, (PowerExtension.complexWithHeads E).pow a b = a ^ b := fun _ _ => rfl
  have hPd : ∀ {a : ℂ} (b : ℂ), a ∈ Complex.slitPlane → (PowerExtension.complexWithHeads E).powDefined a b := fun _ h => .inl h
  have hb : 2 * (1 - 2 * Complex.I) / 5 * (1 + 2 * Complex.I) = 2 := by linear_combination (-8 / 5) * Complex.I_sq
  have w0 : 1 + 2 * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hK : rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.ConstantsAreOffCuts E env := fun q hq => by
    obtain rfl := (show ∀ q ∈ rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.allConstantBases, q = .var "c" by decide) q hq
    exact .inl (by rw [evalWithPowers, ec]; exact hx)
  have bad := (h.substitution_at ⟨rfl, rfl, rfl⟩ hE env hK ?_ (-3 + 4 * Complex.I) ?_ _ (List.mem_singleton_self _)).2.self_of_nhds
  · have at0 : substitutedValueAtWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
        rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.substs "x" "I1" (-3 + 4 * Complex.I) = 3 - 4 * Complex.I := by
      simp only [substitutedValueAtWithPowers, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution, List.lookup]
      read_rule
      rw [K.pow_neg_one, em.1, ec, show (FieldInterpretation.complex.withHeadInterpretation E).ext = E from rfl, hd.1, one_mul]
      exact r2
    change DefinedWithPowers _ _ (Function.update env "x" (substitutedValueAtWithPowers _ _ env
      rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.substs "x" "I1" (-3 + 4 * Complex.I))) _ at bad
    rw [at0] at bad
    read_rule at bad
    have bad := bad.1.2.2
    rw [K.pow_neg_one, em.1, em.2.1, em.2.2, ec, eb.1, ea.1, show (FieldInterpretation.complex.withHeadInterpretation E).ext = E from rfl, hd.1,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), hP, hP, r1, Complex.cpow_one,
      show 1 + 2 * (1 - 2 * Complex.I) / 5 * (3 - 4 * Complex.I) * (1 + 2 * Complex.I)⁻¹ = (-1 : ℂ) by
        rw [← div_eq_mul_inv, ← eq_sub_iff_add_eq', div_eq_iff w0]
        ring_nf
        simp only [Complex.I_sq]
        ring] at bad
    rcases bad with bad | ⟨-, bad⟩
    · norm_num [Complex.mem_slitPlane_iff] at bad
    · exact half bad
  · simp only [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    read_rule
    simp only [ec, eb, ea, em]
    have w1 : 2 * (1 - 2 * Complex.I) / 5 ≠ 0 := left_ne_zero_of_mul (hb.trans_ne two_ne_zero)
    have t2 : (2 : ℂ) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    refine ⟨by ring, ⟨1, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 (by rw [t2]; norm_num)⟩, ?_, ⟨2⁻¹, by norm_num⟩,
      fun ⟨k, hk⟩ => half ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk⟩, Complex.slitPlane_ne_zero hx, ?_⟩
    · rw [t2]
      exact ⟨by simp, by simp⟩
    · exact ⟨one_ne_zero, w1, inv_ne_zero two_ne_zero, inv_ne_zero two_ne_zero, neg_ne_zero.2 one_ne_zero, w1⟩
  · have c1 : ContinuousAt (fun v : ℂ => v ^ (2⁻¹ : ℂ)) (-3 + 4 * Complex.I) := continuousAt_cpow_const hx
    have n1 : ∀ᶠ v in 𝓝 (-3 + 4 * Complex.I), 1 + 2 * (1 - 2 * Complex.I) / 5 * v ^ (2⁻¹ : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.add (continuousAt_const.mul c1)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
        show 1 + 2 * (1 - 2 * Complex.I) / 5 * (-3 + 4 * Complex.I) ^ (2⁻¹ : ℂ) ∈ Complex.slitPlane
        rw [r1, hb]; norm_num [Complex.mem_slitPlane_iff]))
    have n2 : ∀ᶠ v in 𝓝 (-3 + 4 * Complex.I), -1 + 2 * (1 - 2 * Complex.I) / 5 * v ^ (2⁻¹ : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.add (continuousAt_const.mul c1)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
        show -1 + 2 * (1 - 2 * Complex.I) / 5 * (-3 + 4 * Complex.I) ^ (2⁻¹ : ℂ) ∈ Complex.slitPlane
        rw [r1, hb]; norm_num [Complex.mem_slitPlane_iff]))
    have n3 : ∀ᶠ v in 𝓝 (-3 + 4 * Complex.I), (-3 + 4 * Complex.I) * v ∈ Complex.slitPlane :=
      (continuousAt_const.mul continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inr (by norm_num)))
    filter_upwards [n1, n2, n3, Complex.isOpen_slitPlane.mem_nhds hx] with v h1 h2 h3 h4
    simp only [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    simp only [ec, eb, ea, em, hP]
    exact ⟨⟨hPd _ h3, hPd _ h4, hPd _ h1⟩, hPd _ h4, hPd _ h2⟩

end OSR.Rubi
