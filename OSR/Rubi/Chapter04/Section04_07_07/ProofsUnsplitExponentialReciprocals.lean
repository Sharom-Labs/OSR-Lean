module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
import OSR.Toolkit.ExponentialForm

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace UnsplitExponentialReciprocals

/-- The optional shift is kept in the phase of both exponentials. -/
def phase (shift : Bool) : Expr :=
  .app2 .add (if shift then .app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi)) else .var "d")
    (.app2 .mul (.var "e") (.var "x"))

def weight : Expr := .pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))

def trig (sine : Bool) : UnaryOperation := if sine then .csc else .sec

def imaginary : Expr := .head ⟨"nums1", "i"⟩ (.args [])

def exponential (shift : Bool) : Expr := .app1 .exp (.app2 .mul imaginary (phase shift))

/-- Express the trigonometric denominator rationally in one exponential; take the power only after forming the reciprocal. -/
def denominator (sine shift : Bool) : Expr :=
  let y := exponential shift
  let yi := .app2 .div (.int 1) y
  if sine then .app2 .div (.app2 .sub y yi) (.app2 .mul (.int 2) imaginary)
  else .app2 .div (.app2 .add y yi) (.int 2)

def chart (r : CalculusRule) (sine shift : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "UnsplitExponentialReciprocal"
    legacyId := none
    shape := .antiderivRec
    conditions := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul weight (.pow (.app2 .div (.int 1) (denominator sine shift)) (.var "n")))] }

def heads : List HeadSemantics := [Heads.imaginaryUnit]

private theorem denominator_values (sine : Bool) (u : ℂ) :
    let y := Complex.exp (Complex.I * u)
    (if sine then (y - 1 / y) / (2 * Complex.I) else (y + 1 / y) / 2) =
      (if sine then Complex.sin u else Complex.cos u) := by
  obtain ⟨_, -, hC, hS⟩ := (InterpretationLaws.complexWithHeads .none).exponentialForm_exp_imaginary_mul
    (EulerFormulaLaw.complexWithHeads .none) Complex.I_sq u
  cases sine
  · simpa [div_eq_mul_inv, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using (hC _ rfl).symm
  · have hs : Complex.sin u = -Complex.I * (Complex.exp (Complex.I * u) - (Complex.exp (Complex.I * u))⁻¹) * 2⁻¹ := hS _ rfl
    simp only [↓reduceIte, hs, one_div, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring

private theorem pointwise (E : HeadInterpretation ℂ) (hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I)
    (hID : E.headDefined ⟨"nums1", "i"⟩ []) (sine shift : Bool) (ρ : String → ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let D := HasValueOffCuts I P .complex ["x", "I1"] ρ
    let F := .app2 .mul weight (.pow (.app1 (trig sine) (phase shift)) (.var "n"))
    let G := .app2 .mul weight (.pow (.app2 .div (.int 1) (denominator sine shift)) (.var "n"))
    D F → D G ∧ evalWithPowers I P ρ G = evalWithPowers I P ρ F := by
  have hz (u : ℂ) : Complex.exp (Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
  let u := (if shift then ρ "d" + ρ "k" * (Real.pi : ℂ) else ρ "d") + ρ "e" * ρ "x"
  have hv := denominator_values sine u
  cases sine <;> cases shift <;>
    simp only [weight, phase, trig, denominator, exponential, imaginary, Expr.args, Function.update,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, evalWithPowers,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      Bool.false_eq_true, Bool.true_eq, Bool.false_and, ↓reduceIte, List.cons_append, List.nil_append,
      List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, Bool.or_true, Bool.or_false,
      String.reduceBEq, true_and, and_true, false_or, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, FieldInterpretation.fn, FieldInterpretation.fnDefined, PrincipalDomain.complex,
      hI, hID, hz, u, Int.cast_one, Int.cast_ofNat, two_ne_zero, Complex.I_ne_zero,
      mul_ne_zero_iff] at hv ⊢ <;>
    rw [hv]
  all_goals grind [ComplexFunctions.sec, ComplexFunctions.csc]

/-- This reduction covers the full original source domain, even at a vanishing hypergeometric divisor. -/
theorem holds (r : CalculusRule) (sine shift : Bool)
    (hb : r.body = .app2 .mul weight (.pow (.app1 (trig sine) (phase shift)) (.var "n")))
    (hx : r.x = "x") (he : r.excluded = []) (hc : r.offCutComplex = []) :
    (chart r sine shift).HoldsForAllExponentsWithHeads heads .complex := by
  refine ⟨by simp [heads, AllHeadsHaveMeaning, Heads.imaginaryUnit], fun E hE => ?_⟩
  have hi := hE Heads.imaginaryUnit (by simp [heads]) _ rfl
  have hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I := (hi []).1
  have hID : E.headDefined ⟨"nums1", "i"⟩ [] := (hi []).2.2 rfl
  refine ⟨by simp [chart, hc], by simp [chart, he], ?_⟩
  simp only [chart, hx, he, hc, undefinedAtZerosOf, undefinedOnBranchCutsOf, CalculusRule.HoldsOnDomain,
    List.mem_singleton, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, hb, List.not_mem_nil, false_implies, implies_true, forall_true_left]
  intro env t hF
  have hh := hF.mono fun v hv => pointwise E hI hID sine shift (Function.update env "x" v) hv
  refine ⟨fun i hi => by subst i; exact hh.mono (fun _ h => h.1), fun Φ hΦ => ⟨.of_forall (fun _ => trivial), ?_⟩⟩
  have d := hΦ _ rfl
  rw [hh.self_of_nhds.2] at d
  simpa [evalWithPowers, assignmentWithIntegralValues] using d

end UnsplitExponentialReciprocals

/-- Keep the original power base intact while replacing trigonometric calls by exponentials. -/
def rubi04_07_07Rule021ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal : CalculusRule :=
  UnsplitExponentialReciprocals.chart rubi04_07_07Rule021ExpTimesSecPowerClosedForm false true

def rubi04_07_07Rule021ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.heads : List HeadSemantics := UnsplitExponentialReciprocals.heads

theorem rubi04_07_07Rule021ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal_holds_complex : rubi04_07_07Rule021ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.HoldsForAllExponentsWithHeads rubi04_07_07Rule021ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.heads .complex :=
  UnsplitExponentialReciprocals.holds _ _ _ rfl rfl rfl rfl

/-- Keep the original power base intact while replacing trigonometric calls by exponentials. -/
def rubi04_07_07Rule022ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal : CalculusRule :=
  UnsplitExponentialReciprocals.chart rubi04_07_07Rule022ExpTimesSecPowerClosedForm false false

def rubi04_07_07Rule022ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.heads : List HeadSemantics := UnsplitExponentialReciprocals.heads

theorem rubi04_07_07Rule022ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal_holds_complex : rubi04_07_07Rule022ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.HoldsForAllExponentsWithHeads rubi04_07_07Rule022ExpTimesSecPowerClosedFormUnsplitExponentialReciprocal.heads .complex :=
  UnsplitExponentialReciprocals.holds _ _ _ rfl rfl rfl rfl

/-- Keep the original power base intact while replacing trigonometric calls by exponentials. -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal : CalculusRule :=
  UnsplitExponentialReciprocals.chart rubi04_07_07Rule023ExpTimesCscPowerClosedForm true true

def rubi04_07_07Rule023ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.heads : List HeadSemantics := UnsplitExponentialReciprocals.heads

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal_holds_complex : rubi04_07_07Rule023ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.heads .complex :=
  UnsplitExponentialReciprocals.holds _ _ _ rfl rfl rfl rfl

/-- Keep the original power base intact while replacing trigonometric calls by exponentials. -/
def rubi04_07_07Rule024ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal : CalculusRule :=
  UnsplitExponentialReciprocals.chart rubi04_07_07Rule024ExpTimesCscPowerClosedForm true false

def rubi04_07_07Rule024ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.heads : List HeadSemantics := UnsplitExponentialReciprocals.heads

theorem rubi04_07_07Rule024ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal_holds_complex : rubi04_07_07Rule024ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.HoldsForAllExponentsWithHeads rubi04_07_07Rule024ExpTimesCscPowerClosedFormUnsplitExponentialReciprocal.heads .complex :=
  UnsplitExponentialReciprocals.holds _ _ _ rfl rfl rfl rfl

end OSR.Rubi
