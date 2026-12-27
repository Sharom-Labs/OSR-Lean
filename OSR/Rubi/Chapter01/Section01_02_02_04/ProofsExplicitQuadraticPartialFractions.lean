module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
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

/-- RUBI 1.2.2.4 #53: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c"))
  { rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.var "x") (.int 2)) (.var "b") (.var "c") (.int 1) (.int 0) r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions, rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.pow (.var "x") (.int 2)) := by
    simp only [ρ]
    read_powers; simp [toInt_ofNat]
  have hW : DefinedWithPowers I P ρ (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) := by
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
      simpa [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_real : rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsOffAllCuts .complex :=
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_complex : rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_off_all_cuts

/-- RUBI 1.2.2.4 #53: split the first and second powers of the repeated divisor. -/
def rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.var "x") (.int 2)) (.var "b") (.var "c") (.int 1) (.int 0))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.var "b") (.var "c")) (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions, rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.pow (.var "x") (.int 2)) := by
    simp only [ρ]
    read_powers; simp [toInt_ofNat]
  have hW : DefinedWithPowers I P ρ (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) := by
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
      simpa [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.4 #54: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c"))
  { rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.var "x") (.int 2)) (.int 0) (.var "c") (.int 1) (.int 0) r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions, rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.pow (.var "x") (.int 2)) := by
    simp only [ρ]
    read_powers; simp [toInt_ofNat]
  have hW : DefinedWithPowers I P ρ (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) := by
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
      simpa [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions_holds_real : rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions_holds_complex : rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

/-- RUBI 1.2.2.4 #54: split the first and second powers of the repeated divisor. -/
def rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.var "x") (.int 2)) (.int 0) (.var "c") (.int 1) (.int 0))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c")) (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions, rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.pow (.var "x") (.int 2)) := by
    simp only [ρ]
    read_powers; simp [toInt_ofNat]
  have hW : DefinedWithPowers I P ρ (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) := by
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
      simpa [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, quadratic_coordinate_pow_four L, ← pow_mul, Nat.reduceMul, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
