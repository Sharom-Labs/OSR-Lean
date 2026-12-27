module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.QuadraticFractionExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Explicit partial fractions of fixed weighted quadratic denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- RUBI 1.2.1.2 #58: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c"))
  { rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting with
    id := "integration.rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.var "b") (.var "c") (.int 1) (.int 0) r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions, rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c"))
  have hR := R.sq _ hr.1
  have hrd : DefinedWithPowers I P ρ r := by
    simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hr.1
  have hpf := quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.var "b")) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) (r := r) L
    ⟨hW, hY, trivial, trivial, trivial, trivial, hrd⟩
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      convert hR using 1; ring)
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      exact hr.2)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_real : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_complex : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

/-- RUBI 1.2.1.2 #58: split the first and second powers of the repeated divisor. -/
def rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting with
    id := "integration.rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.var "b") (.var "c") (.int 1) (.int 0))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c")) (.int 0)] }

private theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions, rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  have hpf := repeated_quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.var "b")) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) L
    ⟨hW, hY, trivial, trivial, trivial, trivial⟩
    (by
      simp only [ρ]
      read_powers
      linear_combination hr)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.1.2 #84: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c"))
  { rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.var "b") (.var "c") (.int 1) (.int 0) r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions, rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c"))
  have hR := R.sq _ hr.1
  have hrd : DefinedWithPowers I P ρ r := by
    simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hr.1
  have hpf := quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.var "b")) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) (r := r) L
    ⟨hW, hY, trivial, trivial, trivial, trivial, hrd⟩
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      convert hR using 1; ring)
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      exact hr.2)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_real : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_complex : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

/-- RUBI 1.2.1.2 #84: split the first and second powers of the repeated divisor. -/
def rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.var "b") (.var "c") (.int 1) (.int 0))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c")) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions, rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  have hpf := repeated_quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.var "b")) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) L
    ⟨hW, hY, trivial, trivial, trivial, trivial⟩
    (by
      simp only [ρ]
      read_powers
      linear_combination hr)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.1.2 #85: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c"))
  { rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.int 0) (.var "c") (.int 1) (.int 0) r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions, rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c"))
  have hR := R.sq _ hr.1
  have hrd : DefinedWithPowers I P ρ r := by
    simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hr.1
  have hpf := quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.int 0)) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) (r := r) L
    ⟨hW, hY, trivial, trivial, trivial, trivial, hrd⟩
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      convert hR using 1; ring)
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      exact hr.2)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions_holds_real : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions_holds_complex : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

/-- RUBI 1.2.1.2 #85: split the first and second powers of the repeated divisor. -/
def rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.int 0) (.var "c") (.int 1) (.int 0))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c")) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions, rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  have hpf := repeated_quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.int 0)) (c := (.var "c")) (f := (.int 1)) (g := (.int 0)) L
    ⟨hW, hY, trivial, trivial, trivial, trivial⟩
    (by
      simp only [ρ]
      read_powers
      linear_combination hr)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
