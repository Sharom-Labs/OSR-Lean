module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace UnsplitQuadraticSubstitution

def linearRadicand : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))

def quadraticRadicand : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

def substitutedRadicand : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
    (.pow (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.int (-1)))))
    (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-2)))) (.pow (.var "x") (.int 4)))

private theorem quadratic_of_squared_affine {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {a b c d e x y : 𝕜} (he : e ≠ 0) (h : 2 * c * d = b * e) (hy : y ^ 2 = d + e * x) :
    a + c * d ^ 2 * (-(e ^ 2))⁻¹ + c * (e ^ 2)⁻¹ * y ^ 4 = a + b * x + c * x ^ 2 := by
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
  field_simp
  linear_combination e * x * h

def twoOverSlope : Expr := .app2 .mul (.int 2) (.pow (.var "e") (.int (-1)))

def normalizedSqrtIntegrand (numerator : Expr) : Expr :=
  .app2 .mul numerator (.pow (.app2 .root substitutedRadicand (.int 2)) (.int (-1)))

private theorem thin_cuts {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr}
    (hc : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env cs → env "e" ≠ 0 ∧ env "c" ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [linearRadicand, quadraticRadicand] := by
  refine branchCutsAreThin_of_varying_bases fun env h t _ _ z hz => ?_
  obtain ⟨he, hc'⟩ := hc env h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨.of_forall fun _ => by simp [linearRadicand, TermIsDefined],
      (((HasNonzeroDerivativeNear.var t).const_mul he).const_add (env "d")).congr fun v => by
        simp [linearRadicand, exprValue]⟩
  · exact ⟨.of_forall fun _ => by simp [quadraticRadicand, TermIsDefined],
      hasNonzeroDerivativeNear_of_quadratic (a := env "a") (b := env "b") hc' fun v => by
        simp [quadraticRadicand, exprValue, zpow_ofNat]⟩

private theorem root_defined_on_slit (E : HeadInterpretation ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 := by
  change FieldInterpretation.complex.rootDefined z 2
  exact ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hz⟩

private theorem root_ne_zero_on_slit (E : HeadInterpretation ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (FieldInterpretation.complex.withHeadInterpretation E).root z 2 ≠ 0 := by
  intro h
  have hs := (InterpretationLaws.complexWithHeads E).root_sq z (root_defined_on_slit E hz)
  exact Complex.slitPlane_ne_zero hz (by simpa [h] using hs.symm)

end UnsplitQuadraticSubstitution

open UnsplitQuadraticSubstitution

/-- Carry the quadratic's scale inside the square root rather than splitting principal roots. -/
def rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.id ++ "UnsplitQuadratic"
    result := .app2 .mul twoOverSlope (.var "I1")
    integrals := [("I1", normalizedSqrtIntegrand (.int 1))]
    offCutComplex := [linearRadicand, quadraticRadicand] }

def rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

/-- Instance: `a=-1`, `b=2`, `c=d=e=1`, at `x=i`. -/
theorem rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads
      rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts (e := linearRadicand) (es := [quadraticRadicand]) (by decide)
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads]) ?_ ?_
  · intro E
    refine thin_cuts fun env hc => ?_
    simp only [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution] at hc
    read_rule at hc
    tauto
  intro E
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_of_symbolic_derivative
    (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app2 .mul (.app2 .root linearRadicand (.int 2)) (.pow linearRadicand (.int (-1))))) (.var "e")) _ (by decide) rfl
    (by decide) fun env hc t hcut _ => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hcut)
  have ha := (hF.2 linearRadicand (by simp)).2
  have hq := (hF.2 quadraticRadicand (by simp)).2
  clear hcut
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ [linearRadicand, quadraticRadicand])).1,
    evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic,
    rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution, linearRadicand, quadraticRadicand,
    twoOverSlope, normalizedSqrtIntegrand, substitutedRadicand] at hc ha hq ⊢
  read_derived at hc ha hq ⊢
  simp only [L.pow.pow_two] at hq
  have he : env "e" ≠ 0 := by tauto
  have hrel : 2 * env "c" * env "d" = env "b" * env "e" := by linear_combination hc.1
  have hs := L.root_sq _ (root_defined_on_slit E ha)
  simp only [neg_mul, one_mul]
  rw [quadratic_of_squared_affine he hrel hs]
  refine ⟨⟨root_defined_on_slit E ha, Complex.slitPlane_ne_zero ha⟩,
    ⟨⟨⟨⟨neg_ne_zero.2 (pow_ne_zero 2 he), he⟩, root_defined_on_slit E hq⟩, root_ne_zero_on_slit E hq⟩, Complex.slitPlane_ne_zero hq⟩, he, ?_⟩
  have hA := Complex.slitPlane_ne_zero ha
  have hR := root_ne_zero_on_slit E ha
  have hQ := root_ne_zero_on_slit E hq
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "d" + env "e" * t) 2 = R at hs hR ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * t + env "c" * t ^ 2) 2 = S at hQ ⊢
  field_simp
  linear_combination -hs

theorem rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads
      rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts

/-- Carry the quadratic's scale inside the square root rather than splitting principal roots. -/
def rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic : CalculusRule :=
  { rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution with
    id := rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution.id ++ "UnsplitQuadratic"
    result := .app2 .mul twoOverSlope (.var "I1")
    integrals := [("I1", normalizedSqrtIntegrand (.pow (.var "x") (.int 2)))]
    offCutComplex := [linearRadicand, quadraticRadicand] }

def rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

/-- Instance: `a=-1`, `b=2`, `c=d=e=1`, at `x=i`. -/
theorem rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads
      rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts (e := linearRadicand) (es := [quadraticRadicand]) (by decide)
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads]) ?_ ?_
  · intro E
    refine thin_cuts fun env hc => ?_
    simp only [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution] at hc
    read_rule at hc
    tauto
  intro E
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_of_symbolic_derivative
    (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app2 .mul (.app2 .root linearRadicand (.int 2)) (.pow linearRadicand (.int (-1))))) (.var "e")) _ (by decide) rfl
    (by decide) fun env hc t hcut _ => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hcut)
  have ha := (hF.2 linearRadicand (by simp)).2
  have hq := (hF.2 quadraticRadicand (by simp)).2
  clear hcut
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ [linearRadicand, quadraticRadicand])).1,
    evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic,
    rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution, linearRadicand, quadraticRadicand,
    twoOverSlope, normalizedSqrtIntegrand, substitutedRadicand] at hc ha hq ⊢
  read_derived at hc ha hq ⊢
  simp only [L.pow.pow_two] at hq
  have he : env "e" ≠ 0 := by tauto
  have hrel : 2 * env "c" * env "d" = env "b" * env "e" := by linear_combination hc.1
  have hs := L.root_sq _ (root_defined_on_slit E ha)
  simp only [neg_mul, one_mul]
  rw [quadratic_of_squared_affine he hrel hs]
  refine ⟨⟨root_defined_on_slit E ha, Complex.slitPlane_ne_zero ha⟩,
    ⟨⟨⟨⟨neg_ne_zero.2 (pow_ne_zero 2 he), he⟩, root_defined_on_slit E hq⟩, root_ne_zero_on_slit E hq⟩, Complex.slitPlane_ne_zero hq⟩, he, ?_⟩
  have hA := Complex.slitPlane_ne_zero ha
  have hR := root_ne_zero_on_slit E ha
  have hQ := root_ne_zero_on_slit E hq
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "d" + env "e" * t) 2 = R at hs hR ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * t + env "c" * t ^ 2) 2 = S at hQ ⊢
  field_simp
  linear_combination -hs

theorem rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads
      rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts

/-- The normalized substitution for the 4.16 copy. -/
def rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic : CalculusRule := { rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution with
  id := rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.id ++ "UnsplitQuadratic"
  result := rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.result
  integrals := rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.integrals
  offCutComplex := rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.offCutComplex }

def rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

/-- Instance: `a=-1`, `b=2`, `c=d=e=1`, at `x=i`. -/
theorem rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.heads], fun E hE => ?_⟩
  obtain ⟨hthin, h⟩ := rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts.2 E hE
  have hc (env : String → ℂ) (h : ∀ c ∈ rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
      ∀ c ∈ rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro c hm
    apply h
    simp only [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution, rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    tauto
  exact ⟨fun env h => hthin env (hc env h), fun env h' => h env (hc env h')⟩

/-- The normalized substitution for the 4.16 copy. -/
def rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic : CalculusRule := { rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution with
  id := rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution.id ++ "UnsplitQuadratic"
  result := rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.result
  integrals := rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.integrals
  offCutComplex := rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.offCutComplex }

def rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

/-- Instance: `a=-1`, `b=2`, `c=d=e=1`, at `x=i`. -/
theorem rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.heads], fun E hE => ?_⟩
  obtain ⟨hthin, h⟩ := rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic_holds_off_all_cuts.2 E hE
  have hc (env : String → ℂ) (h : ∀ c ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
      ∀ c ∈ rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro c hm
    apply h
    simp only [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution, rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitutionUnsplitQuadratic, rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    tauto
  exact ⟨fun env h => hthin env (hc env h), fun env h' => h env (hc env h')⟩

end OSR.Rubi
