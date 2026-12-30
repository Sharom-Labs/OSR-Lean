module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain

/-! # Homogeneous sources at the collapsed quotient

When the intercepts vanish, the literal quotient substitution can lose
its Jacobian. The source is homogeneous even if branch choices prevent
combining its powers globally. Differentiate its unchanged product
`F` to get `x F' = order F`. This gives `x F/(order+1)` off resonance, and the
locally constant `x F` times a single reciprocal residual at resonance.
No new log cut or combination of source powers is introduced. -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The Euler derivative of a power of a scaled monomial, evaluated
without splitting or composing noninteger powers. -/
private theorem scaled_monomial_deriv {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {t b n p : K} (hn : P.powDefined t n) (hp : P.powDefined (b * P.pow t n) p) :
    HasDerivAt (fun x => P.pow (b * P.pow x n) p)
      (n * p * P.pow (b * P.pow t n) p / t) t := by
  have hu := L.pow.ne_zero _ _ hp
  have ht := L.pow.ne_zero _ _ hn
  have hd := L.pow.hasDerivAt_comp_div (f := fun x => b * P.pow x n) hp
    ((L.pow.hasDerivAt_pow_div hn).const_mul b)
  refine hd.congr_deriv ?_
  field_simp [left_ne_zero_of_mul hu, right_ne_zero_of_mul hu, ht]

/-- `xF` has derivative `(order+1)F`. -/
private theorem euler_primitive_numerator {K : Type} [RCLike K] {F : K → K} {t order : K}
    (ht : t ≠ 0) (hF : HasDerivAt F (order * F t / t) t) :
    HasDerivAt (fun x => x * F x) ((order + 1) * F t) t := by
  refine ((hasDerivAt_id t).mul hF).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

private theorem homogeneous_antiderivative {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F D : Expr} {cs : List Condition}
    (he : ∀ env : String → K, AllConditionsHold I P env cs → ∀ t : K,
      TermIsDefined I P (Function.update env "x" t) F →
        TermIsDefined I P (Function.update env "x" t) D ∧
        exprValue I P (Function.update env "x" t) D ≠ 0 ∧
        HasDerivAt (fun x => x * exprValue I P (Function.update env "x" x) F)
          (exprValue I P (Function.update env "x" t) D *
            exprValue I P (Function.update env "x" t) F) t)
    (constant : ∀ env : String → K, ∀ t : K,
      exprValue I P (Function.update env "x" t) D = exprValue I P env D) :
    AntiderivativeHoldsForAllExponents I P "x" cs F (.app2 .mul (.app2 .mul (.var "x") F) (.pow D (.int (-1)))) := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  obtain ⟨_, hD, hd⟩ := he env hc t hF.self_of_nhds
  rw [constant] at hD hd
  refine ⟨_, _, (hd.div_const (exprValue I P env D)).congr_deriv ?_, rfl, ?_⟩
  · field_simp
  · filter_upwards [hF] with x hx
    obtain ⟨hDD, hne, _⟩ := he env hc x hx
    simp only [TermIsDefined, exprValue, Function.update_self, true_and, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_one, constant, div_eq_mul_inv]
    exact ⟨⟨hx, hDD, hD⟩, trivial⟩

private theorem homogeneous_resonance {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F : Expr} {cs : List Condition} (hF0 : containsNoIntegral ["I1"] F = true)
    (he : ∀ env : String → K, AllConditionsHold I P env cs → ∀ t : K,
      TermIsDefined I P (Function.update env "x" t) F → t ≠ 0 ∧
      HasDerivAt (fun x => x * exprValue I P (Function.update env "x" x) F) 0 t) :
    ReductionHoldsForAllExponents I P "x" cs F
      (.app2 .mul (.app2 .mul (.var "x") F) (.var "I1"))
      [("I1", .app2 .div (.int 1) (.var "x"))] := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, by simpa [containsNoIntegral, Expr.varList] using hF0⟩
    fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨h0, hd⟩ := he env hc t ht
  read_rule
  exact ⟨h0, ht, hd, by field_simp⟩

/-- The homogeneous order plus one for a single zero-intercept binomial. -/
def singleCollapsedOrder : Expr :=
  .app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)

/-- The homogeneous order plus one for the two-root collapse. -/
def pairCollapsedOrder : Expr :=
  .app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)

/-- The zero-intercept source off its homogeneous resonance. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptPower : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.id ++ "ZeroInterceptPower"
    conditions := [.eq (.var "a") (.int 0), .ne singleCollapsedOrder (.int 0)]
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body) (.pow singleCollapsedOrder (.int (-1)))
    integrals := []
    substs := [] }

/-- The zero-intercept source on its homogeneous resonance. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.id ++ "ZeroInterceptResonance"
    conditions := [.eq (.var "a") (.int 0), .eq singleCollapsedOrder (.int 0)]
    shape := .antiderivRec
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body) (.var "I1")
    integrals := [("I1", .app2 .div (.int 1) (.var "x"))]
    substs := [] }

private theorem weighted_single_097_numerator {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (env : String → K) (t : K) (hzero : env "a" = 0)
    (hf : TermIsDefined I P (Function.update env "x" t) rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body) :
    t ≠ 0 ∧ HasDerivAt (fun x => x * exprValue I P (Function.update env "x" x) rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body)
      ((env "m" + (env "n" * env "p") + 1) * exprValue I P (Function.update env "x" t) rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body) t := by
  simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution] at hf ⊢
  read_rule at hf ⊢
  simp only [hzero, zero_add] at hf ⊢
  obtain ⟨hm, hn, hp⟩ := hf
  have ht := L.pow.ne_zero _ _ hn
  refine ⟨ht, euler_primitive_numerator ht ?_⟩
  refine ((L.pow.hasDerivAt_pow_div hm).mul (scaled_monomial_deriv L hn hp)).congr_deriv ?_
  ring

private theorem weighted_single_097_power {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptPower
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  refine homogeneous_antiderivative L (fun env hc t hf => ?_) (fun _ _ => by rfl)
  simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptPower, singleCollapsedOrder] at hc ⊢
  read_rule at hc
  refine ⟨by simp [singleCollapsedOrder, TermIsDefined], ?_, ?_⟩
  · simpa [singleCollapsedOrder, exprValue] using hc.2
  · simpa [singleCollapsedOrder, exprValue] using (weighted_single_097_numerator L env t hc.1 hf).2

theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptPower_holds_real :
    rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptPower.HoldsForAllExponents .real :=
  weighted_single_097_power InterpretationLaws.real

private theorem weighted_single_097_resonance {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  refine homogeneous_resonance L (by decide) fun env hc t hf => ?_
  simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance, singleCollapsedOrder] at hc ⊢
  read_rule at hc
  obtain ⟨ht, hd⟩ := weighted_single_097_numerator L env t hc.1 hf
  exact ⟨ht, by simpa [hc.2] using hd⟩

theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance_holds_real :
    rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance.HoldsForAllExponents .real :=
  weighted_single_097_resonance InterpretationLaws.real

/-- The zero-intercept source off its homogeneous resonance. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "ZeroInterceptPower"
    conditions := [.eq (.var "a") (.int 0), .ne singleCollapsedOrder (.int 0)]
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body) (.pow singleCollapsedOrder (.int (-1)))
    integrals := []
    substs := [] }

/-- The zero-intercept source on its homogeneous resonance. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "ZeroInterceptResonance"
    conditions := [.eq (.var "a") (.int 0), .eq singleCollapsedOrder (.int 0)]
    shape := .antiderivRec
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body) (.var "I1")
    integrals := [("I1", .app2 .div (.int 1) (.var "x"))]
    substs := [] }

private theorem weighted_single_107_numerator {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (env : String → K) (t : K) (hzero : env "a" = 0)
    (hf : TermIsDefined I P (Function.update env "x" t) rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body) :
    t ≠ 0 ∧ HasDerivAt (fun x => x * exprValue I P (Function.update env "x" x) rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body)
      ((env "m" + (env "n" * env "p") + 1) * exprValue I P (Function.update env "x" t) rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body) t := by
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hf ⊢
  read_rule at hf ⊢
  simp only [hzero, zero_add] at hf ⊢
  obtain ⟨hm, hn, hp⟩ := hf
  have ht := L.pow.ne_zero _ _ hn
  refine ⟨ht, euler_primitive_numerator ht ?_⟩
  refine ((L.pow.hasDerivAt_pow_div hm).mul (scaled_monomial_deriv L hn hp)).congr_deriv ?_
  ring

private theorem weighted_single_107_power {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  refine homogeneous_antiderivative L (fun env hc t hf => ?_) (fun _ _ => by rfl)
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower, singleCollapsedOrder] at hc ⊢
  read_rule at hc
  refine ⟨by simp [singleCollapsedOrder, TermIsDefined], ?_, ?_⟩
  · simpa [singleCollapsedOrder, exprValue] using hc.2
  · simpa [singleCollapsedOrder, exprValue] using (weighted_single_107_numerator L env t hc.1 hf).2

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower_holds_real :
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower.HoldsForAllExponents .real :=
  weighted_single_107_power InterpretationLaws.real

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower_holds_complex :
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptPower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (weighted_single_107_power InterpretationLaws.complex)

private theorem weighted_single_107_resonance {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  refine homogeneous_resonance L (by decide) fun env hc t hf => ?_
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance, singleCollapsedOrder] at hc ⊢
  read_rule at hc
  obtain ⟨ht, hd⟩ := weighted_single_107_numerator L env t hc.1 hf
  exact ⟨ht, by simpa [hc.2] using hd⟩

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance_holds_real :
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance.HoldsForAllExponents .real :=
  weighted_single_107_resonance InterpretationLaws.real

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance_holds_complex :
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionZeroInterceptResonance.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (weighted_single_107_resonance InterpretationLaws.complex)

/-- The zero-intercept source off its homogeneous resonance. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
    id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "ZeroInterceptPower"
    conditions := [.eq (.var "a1") (.int 0), .eq (.var "a2") (.int 0), .ne pairCollapsedOrder (.int 0)]
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body) (.pow pairCollapsedOrder (.int (-1)))
    integrals := []
    substs := [] }

/-- The zero-intercept source on its homogeneous resonance. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
    id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "ZeroInterceptResonance"
    conditions := [.eq (.var "a1") (.int 0), .eq (.var "a2") (.int 0), .eq pairCollapsedOrder (.int 0)]
    shape := .antiderivRec
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body) (.var "I1")
    integrals := [("I1", .app2 .div (.int 1) (.var "x"))]
    substs := [] }

private theorem weighted_pair_108_numerator {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (env : String → K) (t : K) (hzero : env "a1" = 0 ∧ env "a2" = 0)
    (hf : TermIsDefined I P (Function.update env "x" t) rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body) :
    t ≠ 0 ∧ HasDerivAt (fun x => x * exprValue I P (Function.update env "x" x) rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body)
      ((env "m" + (2 * env "n" * env "p") + 1) * exprValue I P (Function.update env "x" t) rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body) t := by
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hf ⊢
  read_rule at hf ⊢
  simp only [hzero.1, hzero.2, zero_add] at hf ⊢
  obtain ⟨⟨hm, hn, hp1⟩, _, hp2⟩ := hf
  have ht := L.pow.ne_zero _ _ hn
  refine ⟨ht, euler_primitive_numerator ht ?_⟩
  refine (((L.pow.hasDerivAt_pow_div hm).mul (scaled_monomial_deriv L hn hp1)).mul
    (scaled_monomial_deriv L hn hp2)).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

private theorem weighted_pair_108_power {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  refine homogeneous_antiderivative L (fun env hc t hf => ?_) (fun _ _ => by rfl)
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower, pairCollapsedOrder] at hc ⊢
  read_rule at hc
  refine ⟨by simp [pairCollapsedOrder, TermIsDefined], ?_, ?_⟩
  · simpa [pairCollapsedOrder, exprValue] using hc.2.2
  · simpa [pairCollapsedOrder, exprValue] using (weighted_pair_108_numerator L env t ⟨hc.1, hc.2.1⟩ hf).2

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower_holds_real :
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower.HoldsForAllExponents .real :=
  weighted_pair_108_power InterpretationLaws.real

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower_holds_complex :
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptPower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (weighted_pair_108_power InterpretationLaws.complex)

private theorem weighted_pair_108_resonance {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  refine homogeneous_resonance L (by decide) fun env hc t hf => ?_
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance, pairCollapsedOrder] at hc ⊢
  read_rule at hc
  obtain ⟨ht, hd⟩ := weighted_pair_108_numerator L env t ⟨hc.1, hc.2.1⟩ hf
  exact ⟨ht, by simpa [hc.2.2] using hd⟩

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance_holds_real :
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance.HoldsForAllExponents .real :=
  weighted_pair_108_resonance InterpretationLaws.real

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance_holds_complex :
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionZeroInterceptResonance.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (weighted_pair_108_resonance InterpretationLaws.complex)

end OSR.Rubi
