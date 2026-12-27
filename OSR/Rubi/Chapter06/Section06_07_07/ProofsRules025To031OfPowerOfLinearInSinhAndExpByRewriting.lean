module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: `f + g sinh(d + e x)` for `f^2 + g^2 = 0`, over ℂ

With `w = d/2 - f π/(4 g) + e x/2` one has `f + g sinh(d + e x) = 2 f cosh(w)^2` and
`g cosh(d + e x) = 2 f cosh(w) sinh(w)`. Over ℝ there is no such `f`, `g` other than `0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

theorem Section06_07_07.isotropic_linear_sinh_half_angle_complex {f g : ℂ} (h : f ^ 2 + g ^ 2 = 0) (hg : g ≠ 0) {u w : ℂ}
    (hw : 2 * w = u + -(f * g⁻¹) * (Real.pi / 2)) :
    f + g * Complex.sinh u = 2 * f * Complex.cosh w ^ 2 ∧
      g * Complex.cosh u = 2 * f * Complex.cosh w * Complex.sinh w := by
  have hi : (f * g⁻¹) ^ 2 = -1 := by
    field_simp
    linear_combination h
  have hf : f = f * g⁻¹ * g := by field_simp
  generalize f * g⁻¹ = i at *
  have h1 : Complex.exp (-i * (Real.pi / 2)) = -i := by
    have h3 : (i - Complex.I) * (i + Complex.I) = 0 := by linear_combination hi - Complex.I_sq
    rcases mul_eq_zero.1 h3 with h3 | h3
    · rw [sub_eq_zero.1 h3, show -Complex.I * ((Real.pi : ℂ) / 2) = -(Real.pi / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · rw [eq_neg_of_add_eq_zero_left h3,
        show - -Complex.I * ((Real.pi : ℂ) / 2) = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I, neg_neg]
  have h2 : Complex.exp w ^ 2 = -i * Complex.exp u := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [hw, Complex.exp_add, h1, mul_comm]
  have E0 := Complex.exp_ne_zero u
  have W0 := Complex.exp_ne_zero w
  have i0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have h4 : (Complex.exp w ^ 2)⁻¹ = i * (Complex.exp u)⁻¹ := by
    rw [h2]
    field_simp
    linear_combination -hi
  rw [Complex.sinh, Complex.cosh, Complex.cosh, Complex.sinh, Complex.exp_neg, Complex.exp_neg, hf]
  generalize Complex.exp u = U at *
  constructor
  · have : ((Complex.exp w + (Complex.exp w)⁻¹) / 2) ^ 2 =
        (Complex.exp w ^ 2 + 2 + (Complex.exp w ^ 2)⁻¹) / 4 := by field_simp; ring
    rw [this, h4, h2]
    linear_combination (g * U / 2 - g * U⁻¹ / 2) * hi
  · have : (Complex.exp w + (Complex.exp w)⁻¹) / 2 * ((Complex.exp w - (Complex.exp w)⁻¹) / 2) =
        (Complex.exp w ^ 2 - (Complex.exp w ^ 2)⁻¹) / 4 := by field_simp; ring
    rw [mul_assoc (2 * (i * g)), this, h4, h2]
    linear_combination (g * U⁻¹ / 2 + g * U / 2) * hi

theorem rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting_holds_off_all_cuts : rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting.HoldsOffAllCuts .complex := by
  have L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨-, hq⟩, g0, k, rfl⟩ := hc
  obtain ⟨hF1, -, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have half := Section06_07_07.isotropic_linear_sinh_half_angle_complex hq g0 (u := d + e * x) (w := d * 2⁻¹ + -1 * f * FieldInterpretation.complex.pi * (4 * g)⁻¹ + e * x * 2⁻¹)
    (by change 2 * (d * 2⁻¹ + -1 * f * Real.pi * (4 * g)⁻¹ + e * x * 2⁻¹) = _; field_simp; ring)
  change f + g * Complex.sinh (d + e * x) ≠ 0 at u0
  rw [half.1] at u0
  have C0 : Complex.cosh (d * 2⁻¹ + -1 * f * FieldInterpretation.complex.pi * (4 * g)⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => u0 (by rw [h]; ring)
  have f0 : f ≠ 0 := fun h => u0 (by rw [h]; ring)
  rw [show (2 : ℂ) * k = ((2 * k : ℤ) : ℂ) by push_cast; ring]
  refine ⟨⟨hF1, ⟨mul_ne_zero (by norm_num) g0, L.cosh_defined _⟩, .inr (L.pow.int_defined _ _ C0)⟩,
    ⟨L.pow.int_defined _ _ two_ne_zero, L.pow.int_defined _ _ f0⟩, ?_⟩
  simp only [L.pow.pow_int]
  change _ * (_ * Complex.cosh _ ^ (2 * k)) = _ * (f + g * Complex.sinh (d + e * x)) ^ k
  rw [half.1, mul_zpow, mul_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting_holds_off_all_cuts : rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting.HoldsOffAllCuts .complex := by
  have L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨⟨-, hq⟩, g0, ⟨k, rfl⟩, hn⟩ := hc
  obtain rfl : n = ((-k : ℤ) : ℂ) := by push_cast; linear_combination hn
  obtain ⟨⟨hF1, -, hF2⟩, -, hF3⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF3
  have c0 : Complex.cosh (d + e * x) ≠ 0 := L.pow.ne_zero _ _ hF2
  have half := Section06_07_07.isotropic_linear_sinh_half_angle_complex hq g0 (u := d + e * x) (w := d * 2⁻¹ + e * x * 2⁻¹ + -1 * f * FieldInterpretation.complex.pi * (4 * g)⁻¹)
    (by change 2 * (d * 2⁻¹ + e * x * 2⁻¹ + -1 * f * Real.pi * (4 * g)⁻¹) = _; field_simp; ring)
  change f + g * Complex.sinh (d + e * x) ≠ 0 at u0
  rw [half.1] at u0
  have C0 : Complex.cosh (d * 2⁻¹ + e * x * 2⁻¹ + -1 * f * FieldInterpretation.complex.pi * (4 * g)⁻¹) ≠ 0 := fun h => u0 (by rw [h]; ring)
  have f0 : f ≠ 0 := fun h => u0 (by rw [h]; ring)
  rw [show ¬4 * g = 0 ↔ True from iff_of_true (mul_ne_zero (by norm_num) g0) trivial]
  generalize d * 2⁻¹ + e * x * 2⁻¹ + -1 * f * FieldInterpretation.complex.pi * (4 * g)⁻¹ = w at *
  have hT := L.fn.tanh_eq (w)
  have T0 : FieldInterpretation.complex.fn .tanh (w) ≠ 0 := by
    rw [hT]
    refine mul_ne_zero (fun h => ?_) (inv_ne_zero C0)
    have h2 := half.2
    rw [show Complex.sinh (w) = 0 from h, mul_zero] at h2
    exact (mul_ne_zero g0 c0) h2
  have hc : Complex.cosh (d + e * x) =
      g⁻¹ * FieldInterpretation.complex.fn .tanh (w) * (f + g * Complex.sinh (d + e * x)) := by
    rw [hT, half.1]
    change _ = g⁻¹ * (Complex.sinh _ * (Complex.cosh _)⁻¹) * _
    field_simp
    linear_combination half.2
  refine ⟨⟨hF1, ⟨trivial, L.fn.tanh_of _ C0⟩, L.pow.int_defined _ _ T0⟩,
    L.pow.int_defined _ _ g0, ?_⟩
  simp only [L.pow.pow_int]
  change _ = _ * Complex.cosh (d + e * x) ^ k * (f + g * Complex.sinh (d + e * x)) ^ (-k)
  rw [← half.1] at u0
  rw [hc, mul_zpow, mul_zpow, zpow_neg, zpow_neg, inv_zpow]
  have := zpow_ne_zero k u0
  generalize (f + g * Complex.sinh (d + e * x)) ^ k = Z at *
  field_simp

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_holds_complex_with_heads_aux (E : HeadInterpretation ℂ) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.conditions rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.body F'
      [((.app1 .cosh (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.const .pi))
          (.pow (.app2 .mul (.int 4) (.var "g")) (.int (-1)))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.conditions F'
      rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.result rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hq, g0, he⟩ := hc
  obtain ⟨hF1, hs, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have half := Section06_07_07.isotropic_linear_sinh_half_angle_complex hq g0 (u := d + e * x) (w := d * 2⁻¹ + -1 * f * (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * g)⁻¹ + e * x * 2⁻¹)
    (by change 2 * (d * 2⁻¹ + -1 * f * Real.pi * (4 * g)⁻¹ + e * x * 2⁻¹) = _; field_simp; ring)
  have g4 : ¬4 * g = 0 := mul_ne_zero (by norm_num) g0
  refine ⟨⟨hF1, ⟨g4, L.cosh_defined _⟩, hz⟩, ⟨⟨⟨hs, u0⟩, hF2⟩, ⟨⟨g4, L.cosh_defined _⟩, w0⟩, hz⟩, ?_, ?_⟩
  · clear hz h4
    generalize d * 2⁻¹ + -1 * f * (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * g)⁻¹ + e * x * 2⁻¹ = w at *
    change Complex.cosh w ≠ 0 at w0
    change f + g * Complex.sinh (d + e * x) ≠ 0 at u0
    change n * (g * (Complex.cosh (d + e * x) * e) * (f + g * Complex.sinh (d + e * x))⁻¹) +
      -1 * (2 * n * (Complex.sinh w * (e * 2⁻¹) * (Complex.cosh w)⁻¹)) = 0
    rw [half.1] at u0 ⊢
    have f0 : f ≠ 0 := fun h => u0 (by rw [h]; ring)
    rw [show g * (Complex.cosh (d + e * x) * e) = g * Complex.cosh (d + e * x) * e by ring, half.2]
    field_simp
    ring
  · have cancel : ∀ A B C : ℂ, B ≠ 0 → A * B⁻¹ * (C * B) = C * A := fun _ _ _ h => by field_simp
    exact cancel _ _ _ h4

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.conditions rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.body rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting] at hc'
  simp only [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by
      slope_values [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting]
      exact ⟨mul_ne_zero (by norm_num) hc'.2.1, trivial⟩,
    (hasNonzeroDerivativeNear_cosh t (env "d" * 2⁻¹ + -1 * env "f" * (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * env "g")⁻¹)
      (mul_ne_zero hc'.2.2 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting]
        exact congrArg Complex.cosh (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.heads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.heads]) rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_holds_complex_with_heads_aux E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting]))

end

end OSR.Rubi
