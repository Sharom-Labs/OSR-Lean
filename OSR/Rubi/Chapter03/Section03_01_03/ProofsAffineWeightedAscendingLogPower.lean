module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Ascending logarithm powers with an affine weight

The order tests choose which residual integral to reduce. Differentiation only needs
`b n (p + 1) ≠ 0`, and the complex formula uses the moving logarithm chart.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
    offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
    description := "Raise the logarithm power with an affine weight when b n (p + 1) is nonzero" }

def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests"
    legacyId := rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads : List HeadSemantics := []
def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads : List HeadSemantics := []

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.conditions
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.body rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.result
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hder := (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const (b * n * (p + 1))⁻¹).fun_add
    (h1.const_mul (d * q * (b * n * (p + 1))⁻¹))).fun_add
    (h2.const_mul (-(q + 1) * (b * n * (p + 1))⁻¹))
  refine hasDerivAt_congr_of_forall_eq hder (fun _ => by simp only [neg_mul]) ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (q + (-1)) = P.pow (d + e * t) q / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + (-1)) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads], fun E _ =>
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts :
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsOffAllCutsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_complex :
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex := .of_off_all_cuts (by decide) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_real :
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .real :=
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_complex :
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

/-- The recurrence also works at `p=1/3` and `q=0`; `d=0` is also allowed. -/
def affineLogSample {F : Type} [Field F] (k : String) : F :=
  if k = "p" then 1 / 3 else if k = "q" ∨ k = "d" then 0 else 1

/-- At `x=1` the source is defined and the moving logarithm is off its cut. -/
def AffineLogPowerInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I)
    (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P affineLogSample c) ∧
    DefinedWithPowers I P (Function.update affineLogSample "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    AffineLogPowerInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests ∧
    AffineLogPowerInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests := by
  constructor <;> norm_num [AffineLogPowerInstance, undefinedOnBranchCutsOf, affineLogSample,
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_instance :
    AffineLogPowerInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests ∧
    AffineLogPowerInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests :=
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance

end OSR.Rubi
