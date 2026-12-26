module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.RootQuotient

@[expose] public section

/-! # Opposite charts of binomial powers

The carrier `y` can be a natural or a complex power of `x`. Both bases are
constant multiples of `a + b*y`, so their powered quotient is locally constant.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- A nonintegral order with the old normalized binomial at `-1`. -/
noncomputable def oppositeBinomialEnv : String → ℂ
  | "a" => Complex.I
  | "b" => -2 * Complex.I
  | "p" => 1 / 2
  | "n" => 2
  | _ => 1

/-- When `n = 0`, the opposite base is constant; require only that this value is off the cut. -/
def oppositeBinomialConstant : Condition :=
  .defined (.pow (.app2 .mul (.app2 .add (.var "a") (.var "b"))
    (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (-1))))) (.app2 .div (.int 1) (.int 2)))

macro "opposite_binomial_varies" r:ident E:ident y:term:max : tactic => `(tactic| (
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  have he' : e = ($r:ident).offCutComplex.head! := by simpa [$r:ident] using he
  subst e
  slope_values [$r:ident] at hc
  refine ⟨hF.mono fun z hz => ?_, ?_⟩
  · simp only [$r:ident, List.head!]
    slope_values [$r:ident] at hz ⊢
    grind
  · have hY : HasNonzeroDerivativeNear t (($y : HeadInterpretation ℂ → (String → ℂ) → ℂ → ℂ) $E env) := by
      first
      | exact hasNonzeroDerivativeNear_square t
      | refine hasNonzeroDerivativeNear_power (E := $E) (by tauto) (hF.mono fun z hz => ?_)
        slope_values [$r:ident] at hz
        first | exact hz.1.1 | exact hz.1.2.1
    have hb : env "b" ≠ 0 := by tauto
    have ha : env "a" ≠ 0 := by tauto
    refine (((hY.const_mul hb).const_add (env "a")).const_mul
      (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero ha))).congr fun z => ?_
    simp only [$r:ident, List.head!]
    slope_values [$r:ident]
    ring))

macro "opposite_binomial_thin" r:ident E:ident y:term:max : tactic => `(tactic| (
  let L := InterpretationLaws.complexWithHeads $E
  have hV : BranchCutsAreThin _ (PowerExtension.complexWithHeads $E) "x"
      [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)]
      ($r:ident).body ($r:ident).offCutComplex := by
    opposite_binomial_varies $r:ident $E $y
  intro env hc t hF
  have ha := hc (.ne (.var "a") (.int 0)) (by simp [$r:ident])
  have hb := hc (.ne (.var "b") (.int 0)) (by simp [$r:ident])
  have h := hc (.or (.ne (.var "n") (.int 0)) oppositeBinomialConstant) (by simp [$r:ident])
  rcases h with hn | hConst
  · exact hV env (by simpa only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      using And.intro ha (And.intro hb hn)) t hF
  have ha0 : env "a" ≠ 0 := by
    have ha0 := ha.2.2
    slope_values [$r:ident] at ha0
    exact ha0
  by_cases hn : env "n" ≠ 0
  · exact hV env (by simpa only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      using And.intro ha (And.intro hb (show ConditionHoldsWithPowers _ _ env (.ne (.var "n") (.int 0)) from by
        simp only [ConditionHoldsWithPowers]
        slope_values [$r:ident]
        exact hn))) t hF
  push Not at hn
  have hW : (env "a" + env "b") * (-1 * (env "a")⁻¹) ∈ Complex.slitPlane := by
    simp only [oppositeBinomialConstant, ConditionHoldsWithPowers] at hConst
    slope_values [$r:ident] at hConst
    rcases hConst.2 with hInt | hOff
    · obtain ⟨k, hk, _⟩ := hInt
      exact (one_half_ne_int k (((FieldInterpretation.complex.withHeadInterpretation $E).toInt?_eq _ _).1 hk)).elim
    · have hw := hOff.elim id fun h => (h.2.elim one_half_ne_int).elim
      change (env "a" + env "b") * (-1 * env "a" ^ (-1 : ℂ)) ∈ Complex.slitPlane at hw
      simpa only [Complex.cpow_neg_one] using hw
  refine (eventually_eventually_nhds.2 (hF.mono fun z hz => ?_)).frequently
  apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
  refine ⟨hz, fun e he => ?_⟩
  have he' : e = ($r:ident).offCutComplex.head! := by simpa [$r:ident] using he
  subst e
  simp only [$r:ident, List.head!]
  slope_values [$r:ident] at hz ⊢
  have hd : (PowerExtension.complexWithHeads $E).powDefined z (env "n") := by
    first | exact hz.1.1 | exact hz.1.2.1
  have ha' := L.pow.int_defined (env "a") (-1) ha0
  push_cast at ha'
  refine ⟨⟨hd, .inr ha'⟩, ?_⟩
  change (env "a" + env "b" * z ^ env "n") * (-1 * env "a" ^ (-1 : ℂ)) ∈ Complex.slitPlane
  simpa only [hn, Complex.cpow_zero, Complex.cpow_neg_one, mul_one] using hW))

macro "opposite_binomial_chart" r:ident heads:ident y:term:max : tactic => `(tactic| (
  refine holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, $heads:ident]) ?_ (.inl rfl) ?_
  · intro E
    first
    | opposite_binomial_varies $r:ident E $y
    | opposite_binomial_thin $r:ident E $y
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    have hB := restrictedIntegrandHasValueAndPowers_complex E ($r:ident).conditions ($r:ident).body
      ($r:ident).offCutComplex [] [(($r:ident).offCutComplex.head!, .var "p")] (by simp [$r:ident])
    refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
    have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, $r:ident, List.head!] at hz
    slope_values [$r:ident] at hc hF hz ⊢
    have hU : (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * (($y : HeadInterpretation ℂ → (String → ℂ) → ℂ → ℂ) E env x)) (env "p") := by
      first | exact hF | exact hF.2 | exact hF.1 | exact hF.1.2 | exact hF.1.2.2
    have hU0 := L.pow.ne_zero _ _ hU
    refine ⟨?_, ?_, ?_, ?_⟩
    · grind
    · grind
    · ring
    · have hNew := L.pow_ne hz
      generalize (PowerExtension.complexWithHeads E).pow _ (env "p") = z at hNew ⊢
      field_simp))

end OSR.Toolkit
