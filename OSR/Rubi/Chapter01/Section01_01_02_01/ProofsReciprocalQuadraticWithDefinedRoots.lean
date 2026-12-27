module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Reciprocal quadratics with defined complex square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem defined_nonzero_sqrt {z : ℂ} (h : z ∈ Complex.slitPlane ∨ z = 0)
    (hn : ComplexFunctions.sqrt z ≠ 0) :
    z ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt z ≠ 0 ∧ ComplexFunctions.sqrt z ^ 2 = z := by
  refine ⟨h.resolve_right (fun hz => hn (by simp [hz, ComplexFunctions.sqrt])), hn, ?_⟩
  simp [ComplexFunctions.sqrt]

def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots : CalculusRule := { rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:13"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.var "a") (.int 2)) (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)] }

def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads : List HeadSemantics := []

def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots : CalculusRule := { rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:15"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0)] }

def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads : List HeadSemantics := []

def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots : CalculusRule := { rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:16"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.var "a") (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.int 0)] }

def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads : List HeadSemantics := []

def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots : CalculusRule := { rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:17"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)] }

def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads : List HeadSemantics := []

def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots : CalculusRule := { rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:18"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0)] }

def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots .complex := by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots] at hc ⊢
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, DefinedWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨-, -, ⟨ma, na⟩, ⟨mb, nb⟩, -⟩ := hc
  obtain ⟨ma, na, ea⟩ := defined_nonzero_sqrt ma na
  obtain ⟨mb, nb, eb⟩ := defined_nonzero_sqrt mb nb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots .complex := by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots] at hc ⊢
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, DefinedWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨-, -, ⟨⟨_, mc⟩, nc⟩, -⟩ := hc
  obtain ⟨mc, nc, ec⟩ := defined_nonzero_sqrt mc nc
  generalize ComplexFunctions.sqrt (a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots .complex := by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots] at hc ⊢
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, DefinedWithPowers, Section01_01_02_01.complexWithHeads_lt_zero_iff, DefinedWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨-, -, ⟨ma, na⟩, ⟨mb, nb⟩, -⟩ := hc
  obtain ⟨ma, na, ea⟩ := defined_nonzero_sqrt ma na
  obtain ⟨mb, nb, eb⟩ := defined_nonzero_sqrt mb nb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt (-1 * b) = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots .complex := by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots] at hc ⊢
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, DefinedWithPowers, Section01_01_02_01.complexWithHeads_lt_zero_iff, DefinedWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨-, -, ⟨ma, na⟩, ⟨mb, nb⟩, -⟩ := hc
  obtain ⟨ma, na, ea⟩ := defined_nonzero_sqrt ma na
  obtain ⟨mb, nb, eb⟩ := defined_nonzero_sqrt mb nb
  generalize ComplexFunctions.sqrt (-1 * a) = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots.heads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots .complex := by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots] at hc ⊢
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_lt_zero_iff, DefinedWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨-, -, ⟨⟨_, mc⟩, nc⟩, -⟩ := hc
  obtain ⟨mc, nc, ec⟩ := defined_nonzero_sqrt mc nc
  generalize ComplexFunctions.sqrt (-1 * a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

private def rootSampleEnv (a b : ℂ) : String → ℂ
  | "a" => a
  | "b" => b
  | _ => 0

private def RootSample (a b : ℂ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (rootSampleEnv a b) c) ∧
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (rootSampleEnv a b) r.body

/-- The five formulas admit nonreal coefficients; the normalized cut argument at x = 0 is 1. -/
example :
    RootSample (1 + Complex.I) 1 rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots ∧
    RootSample (1 + Complex.I) 1 rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots ∧
    RootSample (1 + Complex.I) (-1) rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots ∧
    RootSample (-(1 + Complex.I)) 1 rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots ∧
    RootSample (1 + Complex.I) (-1) rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots := by
  have hz : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.add_re] at this
  have hslit : (1 + Complex.I : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by norm_num [Complex.add_re])
  norm_num [RootSample, rootSampleEnv, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, Section01_01_02_01.complexWithHeads_rootDefined_two_iff,
    Section01_01_02_01.complexWithHeads_root_two_eq_sqrt,
    Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complexWithHeads_pow_two,
    Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one,
    Toolkit.complex_sqrt_eq_zero, hz, hslit,
    rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm,
    rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm,
    rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm,
    rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm,
    rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormWithDefinedRoots, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm]
  have hn : -Complex.I + (-1 : ℂ) ≠ 0 := by
    convert neg_ne_zero.mpr hz using 1; ring
  exact ⟨hn, Or.inl hn⟩

end OSR.Rubi
