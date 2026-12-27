module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRule007XPowerOverLogOfXPowerSubstitution
public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules008To009OfXPower -- shake: keep (proof discovery)
public import OSR.Toolkit.BasePowers
import Mathlib.Data.String.Basic
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.InverseFunctionPowers
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.RealRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 3.1.2 #11 where `x ^ (m q)` has a value: `m q` is an integer, or `q` or `n` is not one, or
`d (-1) ^ q` is negative. -/
def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate : CalculusRule := {rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting with
  id := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "q"))) (.or (.nint (.var "n")) (.or (.nint
      (.var "q"))
    (.gt (.int 0) (.app2 .mul (.var "d") (.pow (.int (-1)) (.var "q"))))))]}

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_of_laws (L : InterpretationLaws I P) (C : OffCutPowers I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.conditions rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.body
      rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.result rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (by simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate, List.mem_singleton]; rfl))
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : P.powDefined x (m * q) := by
    rcases hb with h | h | h | h
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inl h)
    · rcases C.all_or _ _ h3 with h7 | ⟨⟨k, h7⟩, -⟩
      · exact h7 _
      · exact absurd h7 (h k)
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inr (.inl (by simpa using h)))
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inr (.inr h.2))
  have h7 := L.alg.ne_zero _ _ h6
  refine ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, hasDerivAt_zero_nested_pow_ratio L h1 h2 h6⟩

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_real : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real OffCutPowers.real

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_off_all_cuts : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
    rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.complex OffCutPowers.complex

open OSR.Calculus in
/-- `rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.withConstantsOffCut with id := "integration.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_off_all_cuts

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.conditions rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.body rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.result rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "c" = c, env "n" = n at *
  obtain rfl := hc
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := n + -1 * 1 + -1) (r := P.pow (d * x) (n + -1 * 1) *
      (d * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨H2, H3⟩, H4⟩, ⟨H1, hp1.1, mul_ne_zero ((L.pow_ne H2)) (inv_ne_zero
      ((L.pow.ne_zero _ _ H2)))⟩, fun ψ => ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize P.pow (d * x) (n + -1 * 1) = X2 at *
  generalize I.ln (c * X1) = X3 at *
  field_simp
  ring

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_real : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.HoldsForAllExponents .real := rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_complex : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.x rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
        rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals
        rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "n"))⁻¹, fun v => P.pow v (env "n"), fun v hF => ?_⟩
  simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  obtain ⟨k₁, ⟨k₂, k₃⟩, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₂
  have hN := L.alg.ne_zero _ _ k₂
  have hd : HasStrictDerivAt (fun w => P.pow w (env "n")) ((env "n") * P.pow v
      (env "n") * v⁻¹) v := by
    simpa using hasStrictDerivAt_mul_pow L.pow k₂ 1
  refine ⟨hasDerivAt_const _ _, k₂, fun E hE _ => ⟨by rw [hE "n" (by decide) (by decide)]; exact h0,
    hE "n" (by decide) (by decide)⟩, ⟨k₃, k₄⟩, _,
    hd, mul_ne_zero (mul_ne_zero h0 hN) (inv_ne_zero hv), ?_⟩
  rw [hq, L.pow.pow_eq_pow_mul_zpow (p := (env "n")) (q := (env "n") + -1) (-1) hv (by push_cast; rfl),
      zpow_neg_one]
  field_simp

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution .real :=
  substitutionHoldsForAllExponents_of_constant_factor_near (by decide) fun env H₀ => by
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.exists_int_eval_eq_of_condition (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨((env "c") ^ ((env "m") + 1))⁻¹, fun v => Real.log ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_ln_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow,
          RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    rw [show FieldInterpretation.real.ln = Real.log from rfl] at hF₀ ⊢
    obtain ⟨k₁, k₂, k₃⟩ := hF₀
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul k₂.ne'
    have hv : v ≠ 0 := right_ne_zero_of_mul k₂.ne'
    have h1 : ∃ k : ℤ, (env "m") + 1 = k := hm.imp' (· + 1) fun k h => by push_cast; rw [h]
    have r := RealRule.rpow_ne_zero (.inl h1) hc
    have e : Real.exp (((env "m") + 1) * Real.log ((env "c") * v)) = (env "c") ^ ((env "m") + 1) *
        (v ^ (env "m") * v) := by
      rw [mul_comm, ← Real.rpow_def_of_pos k₂, RealRule.mul_rpow_of_int_exponent h1, Real.rpow_add_one hv]
    refine ⟨⟨k₂, rfl⟩, fun E hE hx => ?_, k₃, _,
      (Real.hasStrictDerivAt_log k₂.ne').comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_,
          ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide)]
      exact ⟨⟨.inr ⟨hc, h1⟩, r⟩, rfl⟩
    · simp [hc, hv]
    · rw [e]
      generalize (env "c") ^ ((env "m") + 1) = C at r ⊢
      generalize ((env "a") + (env "b") * Real.log ((env "c") * v)) ^ (env "p") = T
      field_simp

end OSR.Rubi
