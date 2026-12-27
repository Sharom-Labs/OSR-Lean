module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules007To031AndVersion4_16Rule027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- In the real field, keep the quadratic together rather than factoring it through √(-b²).
The factor `|d|^m` is written as `(d²)^(m/2)` to use only the operations in the rule. -/
def rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionQuadraticForm : CalculusRule :=
  let R := rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution
  let halfM := .app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))
  let T := .app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "a"))) (.pow (.var "b") (.int (-1)))
  let Q := .app2 .add (.int 1) (.pow T (.int 2))
  let K := .app2 .mul (.pow (.pow (.var "d") (.int 2)) halfM) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))
  { R with
    id := R.id ++ "QuadraticForm"
    conditions := [.nint (.var "m"), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)]
    result := .app2 .mul K (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "n")) (.pow Q (.app2 .add halfM (.int (-1)))))]
    description := "Real tangent substitution without factoring a positive quadratic" }

private theorem real_tan_quadratic_identity {a b d f s c m n : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (hc : c ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hU : 0 < d * c⁻¹) :
    let T := s * c⁻¹
    let Y := a + b * T
    let Q := 1 + ((Y + -1 * a) * b⁻¹)^2
    let dy := b * ((1 + T^2) * f)
    0 < Q ∧ dy ≠ 0 ∧ (d^2)^(m * 2⁻¹) * (b*f)⁻¹ * (Y^n * Q^(m * 2⁻¹ + -1) * dy) =
      (d * c⁻¹)^m * Y^n := by
  intro T Y Q dy
  have hT : (Y + -1 * a) * b⁻¹ = T := by dsimp [Y]; field_simp; ring
  have hQ : Q = 1 + T^2 := by dsimp only [Q]; rw [hT]
  have hQ' : Q = (c⁻¹)^2 := by
    rw [hQ]
    dsimp [T]
    field_simp
    linarith
  have hq : 0 < Q := by rw [hQ']; positivity
  have hdy : dy = b * (Q * f) := by dsimp only [dy]; rw [hQ]
  refine ⟨hq, by rw [hdy]; exact mul_ne_zero hb (mul_ne_zero hq.ne' hf), ?_⟩
  have hU2 : d^2 * Q = (d*c⁻¹)^2 := by rw [hQ']; ring
  have hp : (d*c⁻¹)^m = (d^2)^(m * 2⁻¹) * Q^(m * 2⁻¹) := by
    rw [← Real.mul_rpow (sq_nonneg _) hq.le, hU2, ← Real.rpow_two, ← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [hp, hdy, Real.rpow_add hq, Real.rpow_neg_one]
  field_simp

/-- The quadratic is positive on the entire original real domain. -/
theorem rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionQuadraticForm_holds_real :
    rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionQuadraticForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionQuadraticForm,
    rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution] at hc h0 ⊢
  slope_values [rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  obtain ⟨hm, hd, hf, hb⟩ := hc
  refine ⟨(d^2)^(m * 2⁻¹) * (b*f)⁻¹, .of_forall fun x hx => ?_⟩
  simp only [real_pow_defined_iff, real_pow_eq, Real.rpow_neg_one, Real.rpow_two, L.fn.sec_eq, L.fn.tan_eq] at hx ⊢
  simp only [show FieldInterpretation.real.sin = Real.sin from rfl,
    show FieldInterpretation.real.cos = Real.cos from rfl] at hx ⊢
  have hc : Real.cos (e + f*x) ≠ 0 := L.fn.tan_ne _ (by tauto)
  have hp : 0 < d * (Real.cos (e + f*x))⁻¹ := by
    rcases hx.1.2 with h | ⟨_, j, hj⟩
    · exact h
    · exact False.elim (hm ⟨j, hj⟩)
  have H := real_tan_quadratic_identity (a := a) (b := b) (d := d) (f := f) (m := m) (n := n)
    hb hd hf hc (Real.sin_sq_add_cos_sq (e+f*x)) hp
  refine ⟨⟨hx.2.1, FunctionHasDerivativeAt.tan L.fn hx.2.1 rfl⟩,
    ⟨hx.2.2, hb, .inl H.1⟩,
    ⟨.inl (by positivity), mul_ne_zero hb hf⟩, trivial, H.2.2, H.2.1⟩


/-- Rationalize both trigonometric functions in the same exponential coordinate, without
splitting either of the two original powers. -/
def secantTangentExponentialForm (R : CalculusRule) : CalculusRule :=
  let i := .head ⟨"nums1", "i"⟩ (.args [])
  let θ := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
  let Y := .app1 .exp (.app2 .mul i θ)
  let X := .var "x"
  let X2 := .pow X (.int 2)
  let D := .pow (.app2 .add (.int 1) X2) (.int (-1))
  let S := .app2 .mul (.app2 .mul (.int 2) X) D
  let T := .app2 .mul (.app2 .mul (.int (-1)) i) (.app2 .mul (.app2 .add X2 (.int (-1))) D)
  let U := .app2 .mul (.var "d") S
  let V := .app2 .add (.var "a") (.app2 .mul (.var "b") T)
  let H := .app2 .mul (.pow X (.int (-1))) (.app2 .mul (.pow U (.var "m")) (.pow V (.var "n")))
  let K := .pow (.app2 .mul i (.var "f")) (.int (-1))
  { R with
    id := R.id ++ "ExponentialForm"
    conditions := [.ne (.var "f") (.int 0)]
    result := .app2 .mul K (.var "I1")
    integrals := [("I1", H)]
    substs := [("I1", Y)]
    description := "Complex substitution using a nonzero exponential coordinate, with the input powers intact" }

def rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm : CalculusRule :=
  secantTangentExponentialForm rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution

noncomputable def rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads : List HeadSemantics :=
  [OSR.Heads.imaginaryUnit]

def rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm : CalculusRule :=
  secantTangentExponentialForm rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution

noncomputable def rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads : List HeadSemantics :=
  [OSR.Heads.imaginaryUnit]

private theorem complex_tan_sec_in_exp {z : ℂ} (hc : Complex.cos z ≠ 0) :
    let Y := Complex.exp (Complex.I*z)
    let Q := 1 + Y^2
    Q ≠ 0 ∧ (2 * Y) * Q⁻¹ = (Complex.cos z)⁻¹ ∧
      (-1 * Complex.I) * ((Y^2 + -1) * Q⁻¹) = Complex.tan z := by
  intro Y Q
  have hY : Y ≠ 0 := Complex.exp_ne_zero _
  have hQ : Q = 2 * Complex.cos z * Y := one_add_exp_sq z
  refine ⟨by rw [hQ]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc) hY, ?_, ?_⟩
  · rw [hQ]
    field_simp
  · have h2 : Y^2 = Complex.exp (2 * (z * Complex.I)) := by
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring
    simpa only [Q, h2, add_comm (1 : ℂ), sub_eq_add_neg, neg_one_mul] using ((tan_eq_exp_ratio z).1).symm

/-- The exponential coordinate preserves both values and their branch domains. -/
theorem rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads
      rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm .complex := by
  let hs := rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads
  refine ⟨by simp [AllHeadsHaveMeaning, hs, rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads,
    Heads.imaginaryUnit], fun E hE => ?_⟩
  have hi := imaginaryUnit_complex (l := hs) (by simp [hs,
    rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads]) hE
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_complex (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm,
    secantTangentExponentialForm, rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution] at hc h0 ⊢
  slope_values [rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  have hf : f ≠ 0 := hc
  refine ⟨(Complex.I * f)⁻¹, .of_forall fun x hx => ?_⟩
  have hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi.1
  have hid : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi.2
  have hexp : (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp := rfl
  have htan : (FieldInterpretation.complex.withHeadInterpretation E).tan = Complex.tan := rfl
  have hcos' : (FieldInterpretation.complex.withHeadInterpretation E).cos = Complex.cos := rfl
  simp only [hi', hid, hexp, htan, true_and, and_true]
  have hP : Complex.I * f ≠ 0 := mul_ne_zero Complex.I_ne_zero hf
  have hcos : Complex.cos (e+f*x) ≠ 0 := L.fn.tan_ne _ hx.2.1
  have hY := Complex.exp_ne_zero (Complex.I * (e+f*x))
  have h := complex_tan_sec_in_exp hcos
  simp only [L.fn.sec_eq, hcos', htan] at hx
  refine ⟨⟨hY, ⟨h.1, ?_⟩, h.1, ?_⟩, hP, ?_, mul_ne_zero hY hP⟩
  · rw [h.2.1]; exact hx.1.2
  · rw [h.2.2]; exact hx.2.2
  · simp only [h.2.1, h.2.2, L.fn.sec_eq, hcos']
    field_simp

theorem rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads
      rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm .complex := .of_off_all_cuts (by decide) rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm_holds_off_all_cuts

/-- The older rule has the same input and uses the same exponential substitution. -/
theorem rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm.heads
      rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitutionExponentialForm_holds_off_all_cuts

end OSR.Rubi
