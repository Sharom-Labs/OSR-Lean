module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-! # Scaled monomial rewritings beside a binomial and a trinomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def scaleNonzero : Condition := .ne (.var "f") (.int 0)

private def ordersWithValues : List Condition :=
  [.int (.fn "k" (.args [.var "m"])),
   .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
   .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))]

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem scaled_power_defined (L : InterpretationLaws I P) {env : String → 𝕜} {t : 𝕜} {F : Expr}
    (occurs : Expr.occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) F = true)
    (h : TermIsDefined I P (Function.update env "x" t) F) : P.powDefined (env "f" * t) (env "m") := by
  have hd := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) h
    (by simpa [Expr.isArgList] using occurs)
  simpa [TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, Expr.closed] using hd

private theorem residual_monomial_defined (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P)
    (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m)
    {F : Expr} (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (hf : Expr.occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P (scaleNonzero :: ordersWithValues) F "m" := by
  intro env hc t hF
  have h := L.powDefined_x_of_pow_occurs (by decide : "n" ≠ "x") hF hn
  have hm := hc.conditionHolds_of_contains_condition (by decide : hasCondition (scaleNonzero :: ordersWithValues)
    (.or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))) = true)
  rcases hm with hni | ⟨_, m, hm⟩ | ⟨_, _, hpos⟩
  · exact A _ h (by simpa [exprValue] using hni.2)
  · have hm' : env "m" = (m : 𝕜) := by simpa [exprValue] using hm
    rw [hm']
    exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ h)
  · exact unscale (by simpa [exprValue] using hpos) (scaled_power_defined L hf hF)
private theorem scale_nonzero_from_input (L : InterpretationLaws I P) {env : String → 𝕜} {t : 𝕜} {F : Expr}
    (occurs : Expr.occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) F = true)
    (h : DefinedWithPowers I P (Function.update env "x" t) F) :
    ConditionHoldsWithPowers I P env scaleNonzero := by
  have hp := scaled_power_defined L occurs ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h)
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  simpa [scaleNonzero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hf

private theorem reduction_without_explicit_scale (L : InterpretationLaws I P) {F G : Expr} {hs : List (String × Expr)}
    (occurs : Expr.occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) F = true)
    (h : ReductionHoldsForAllExponents I P "x" (scaleNonzero :: ordersWithValues) F G hs) :
    ReductionHoldsForAllExponents I P "x" ordersWithValues F G hs := by
  intro env hc t hd
  apply h env _ t hd
  intro c hmem
  rcases List.mem_cons.1 hmem with rfl | hmem
  · exact scale_nonzero_from_input L occurs hd.self_of_nhds
  · exact hc c hmem

end

private theorem unscale_real (E : HeadInterpretation ℝ) {f t m : ℝ}
    (hf : (FieldInterpretation.real.withHeadInterpretation E).lt 0 f)
    (h : (PowerExtension.realWithHeads E).powDefined (f * t) m) : (PowerExtension.realWithHeads E).powDefined t m := by
  change 0 < f at hf
  change 0 < f * t ∨ (f * t ≠ 0 ∧ ∃ j : ℤ, m = j) at h
  exact h.imp (pos_of_mul_pos_right · hf.le) fun ⟨ht, hm⟩ => ⟨right_ne_zero_of_mul ht, hm⟩

private theorem unscale_complex (E : HeadInterpretation ℂ) {f t m : ℂ}
    (hf : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 f)
    (h : (PowerExtension.complexWithHeads E).powDefined (f * t) m) : (PowerExtension.complexWithHeads E).powDefined t m := by
  obtain ⟨-, hfim, hfre⟩ := hf
  have hfpos : 0 < f.re := hfre
  change f * t ∈ Complex.slitPlane ∨ (f * t ≠ 0 ∧ ∃ j : ℤ, m = j) at h
  refine h.imp (fun ht => ?_) fun ⟨ht, hm⟩ => ⟨right_ne_zero_of_mul ht, hm⟩
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hfim, zero_mul, sub_zero, add_zero] at ht
  exact ht.imp (pos_of_mul_pos_right · hfpos.le) (right_ne_zero_of_mul ·)

/-- The rewritten power is defined when `n` is nonintegral, `m` is integral, or `f` is positive. -/
def rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:87"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:88"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads

private theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:15"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:16"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads

private theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:75"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:76"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads

private theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.body rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.result rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:79"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.body rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.result rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:80"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "f") (.int 0)))] }

noncomputable def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads : List HeadSemantics := rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads

private theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) (unscale : ∀ {f t m}, I.lt 0 f → P.powDefined (f * t) m → P.powDefined t m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.conditions rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.body rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.result rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.integrals :=
  reduction_without_explicit_scale L (by decide) <|
    L.reductionHolds_scaled_monomial_with_integer_part "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (residual_monomial_defined L A unscale (by decide) (by decide))

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) (unscale_real E)⟩

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers.heads, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) (unscale_complex E)⟩

/-- One admissible interpretation of the integer-part head. -/
private def sampleHead {𝕜 : Type} [RCLike 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def sampleEnv {𝕜 : Type} [RCLike 𝕜] (v : 𝕜) (key : String) : 𝕜 :=
  if key = "n" ∨ key = "n2" then 0 else if key = "x" then v else 1

/-- At `x = 1`, take `n = n2 = 0`, and all other parameters equal to one. -/
private def RealScaledMonomialInstance (R : CalculusRule) : Prop :=
  let E : HeadInterpretation ℝ := sampleHead
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P (sampleEnv 1) c) ∧
  (∀ᶠ t in 𝓝 (1 : ℝ), DefinedWithPowers I P (sampleEnv t) R.body)

private def ComplexScaledMonomialInstance (R : CalculusRule) : Prop :=
  let E : HeadInterpretation ℂ := sampleHead
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues I P .complex (sampleEnv 1) c) ∧
  (∀ᶠ t in 𝓝 (1 : ℂ), HasValueOffCuts I P .complex R.varyingVariables (sampleEnv t) R.body)

private theorem real_trinomial_instance : RealScaledMonomialInstance rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers := by
  dsimp only [RealScaledMonomialInstance]
  constructor
  · norm_num [rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, sampleHead, sampleEnv, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, intValue?_eq_some_iff]
  · refine (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).mono fun t h => ?_
    norm_num [rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, sampleHead, sampleEnv, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Real.rpow_zero, Real.rpow_one, h]

private theorem complex_trinomial_instance : ComplexScaledMonomialInstance rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers := by
  dsimp only [ComplexScaledMonomialInstance]
  constructor
  · norm_num [rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, sampleHead, sampleEnv, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · have hnear : ∀ᶠ t in 𝓝 (1 : ℂ), t ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    refine hnear.mono fun t h => ?_
    rw [Complex.mem_slitPlane_iff] at h
    norm_num [rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, sampleHead, sampleEnv, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.cpow_one, Complex.mem_slitPlane_iff, h]

private theorem real_binomial_instance : RealScaledMonomialInstance rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers := by
  dsimp only [RealScaledMonomialInstance]
  constructor
  · norm_num [rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting, sampleHead, sampleEnv, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, intValue?_eq_some_iff]
  · refine (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).mono fun t h => ?_
    norm_num [rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting, sampleHead, sampleEnv, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Real.rpow_zero, Real.rpow_one, h]

private theorem complex_binomial_instance : ComplexScaledMonomialInstance rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers := by
  dsimp only [ComplexScaledMonomialInstance]
  constructor
  · norm_num [rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting, sampleHead, sampleEnv, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · have hnear : ∀ᶠ t in 𝓝 (1 : ℂ), t ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    refine hnear.mono fun t h => ?_
    rw [Complex.mem_slitPlane_iff] at h
    norm_num [rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers, rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewriting, sampleHead, sampleEnv, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.cpow_one, Complex.mem_slitPlane_iff, h]

example : RealScaledMonomialInstance rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers :=
  ⟨real_trinomial_instance, complex_trinomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers :=
  ⟨real_binomial_instance, complex_binomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers :=
  ⟨real_trinomial_instance, complex_trinomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers :=
  ⟨real_binomial_instance, complex_binomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers :=
  ⟨real_trinomial_instance, complex_trinomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers :=
  ⟨real_binomial_instance, complex_binomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers :=
  ⟨real_trinomial_instance, complex_trinomial_instance⟩

example : RealScaledMonomialInstance rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers ∧ ComplexScaledMonomialInstance rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers :=
  ⟨real_binomial_instance, complex_binomial_instance⟩

end OSR.Rubi
