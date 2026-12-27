module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.2.1 #80, over ℝ. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hd, hbd, a0, b0, f0, d0⟩ := hcs
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have eb : ∀ u, a + b * Real.sin u = a + b * d * (d * Real.sin u) := fun u => by
    linear_combination (-b * Real.sin u) * hd2
  simp only [eb] at *
  have hab0 : 0 < a + b * d := by
    have : a ^ 2 < (b * d) ^ 2 := by rw [mul_pow, hd2, mul_one]; exact hab
    linarith [(abs_lt.1 ((sq_lt_sq.1 this).trans_eq (abs_of_pos hbd))).1]
  have h : ∀ᶠ v in 𝓝 t, 0 < d * Real.sin (e + f * v) ∧
      0 < a + b * d * (d * Real.sin (e + f * v)) := hF.2.mono fun v hv => by
    have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), pos_of_sqrt_ne (left_ne_zero_of_mul this)⟩
  have hl1 := h.mono fun v hv => (cos_div_one_add_sign_mul_sin_mem_Icc hd hv.1).1
  have hl2 := h.mono fun v hv => (cos_div_one_add_sign_mul_sin_mem_Icc hd hv.1).2
  have hdF := h.mono fun v hv => realEllipticDomain_arcsin_cos_div_one_add_sin hd hv.1 hab0 hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + d * Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have dg := hasDerivAt_arcsin_cos_div_one_add_sin hd pS
  have hS := one_sub_mul_sin_arcsin_cos_div_sq hd pS hab0
  have p1 : 0 < 1 + d * Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((hasDerivAt_realEllipticF_comp (g := fun v => Real.arcsin (Real.cos (e + f * v) * (1 + d * Real.sin (e + f * v))⁻¹))
    hdF.self_of_nhds dg hS).const_mul
    (-(2 * d * ((√(a + b * d))⁻¹ * f⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by dsimp only; ring)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  generalize √(a + b * d * (d * Real.sin (e + f * t))) = Y at *
  generalize √(a + b * d) = Z at *
  field_simp
  rw [hd2, Real.sq_sqrt zero_le_two, mul_one]

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- RUBI 4.1.2.1 #80 for real `a`, over ℝ. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.heads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate .real :=
  ⟨rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_holds_real.1, fun E hE env hcs => rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_holds_real.2 E hE env fun _ m =>
    hcs _ (List.mem_append_left [_] m)⟩

/-- RUBI 4.1.2.1 #80 for real `a`, in any interpretation with these laws. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
      (Rs : SqrtOneSubDivLaw I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.conditions rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.body
      rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hd, hβ, a0, b0, f0, d0, ha⟩ := hcs
  have hd : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> ring
  have eb : ∀ u, a + b * I.sin u = a + b * d * (d * I.sin u) := fun u => by
    linear_combination (-b * I.sin u) * hd
  simp only [eb] at *
  obtain ⟨p1, p2⟩ := T.abs a (b * d) ha hβ (by
    have := R.neg_pos _ hab
    rwa [show -(a ^ 2 + -b ^ 2) = (b * d) ^ 2 - a ^ 2 by rw [mul_pow, hd]; ring] at this)
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (d * I.sin (e + f * v)) ∧
      SquareRootDefinedAndNonzero I (a + b * d * (d * I.sin (e + f * v))) := by
    filter_upwards [hF.1.1, hF.1.2, hF.2] with v g1 g2 g3
    have g3 : I.root (a + b * d * (d * I.sin (e + f * v))) 2 * I.root (d * I.sin
        (e + f * v)) 2 ≠ 0 :=
      K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g3)
    exact ⟨.of_root_ne_zero R g2 (right_ne_zero_of_mul g3), .of_root_ne_zero R g1 (left_ne_zero_of_mul g3)⟩
  have g := h.mono fun v hv => T.radicands_and_hasDerivAt_cos_div_one_add_sin (β := b * d) (f := f) (e := e) C R S Rs hd hβ p1 p2
    hv.1 hv.2
  dsimp only at g
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (g.mono fun v hv => hv.2.1.1) (g.mono fun v hv => hv.2.2.1.1)
    g.self_of_nhds.2.2.2
  obtain ⟨q1, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  rw [q2, q3] at g3
  have k0 := (SquareRootDefinedAndNonzero.of_pos R p1).ne R
  refine ⟨⟨⟨(R.pos _ p1).1, .inl ⟨f0, k0⟩⟩, ⟨⟨g.mono fun v hv => .inl hv.1.2, g1⟩,
    .inl (R.pos _ p1).2⟩, g2⟩, ((g3.const_mul (-(2 * d * ((I.root
      (a + b * d) 2)⁻¹ * f⁻¹)))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => by dsimp only; ring)⟩
  have k1 := q1.ne R
  have k2 := h.self_of_nhds.1.ne R
  have k3 := h.self_of_nhds.2.ne R
  have k4 := q1.2
  have k5 := R.sq _ q1.1
  have k6 := (SquareRootDefinedAndNonzero.of_pos R T.two_pos).ne R
  have k7 := R.sq _ (R.pos _ T.two_pos).1
  generalize 1 + d * I.sin (e + f * t) = z at *
  generalize I.root z 2 = Z at *
  generalize I.root (d * I.sin (e + f * t)) 2 = X at *
  generalize I.root (a + b * d * (d * I.sin (e + f * t))) 2 = Y at *
  generalize I.root (a + b * d) 2 = W at *
  generalize I.root 2 2 = q at *
  subst k5
  field_simp
  linear_combination 2 * hd - k7

/-- RUBI 4.1.2.1 #80 for real `a`, over ℂ. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.heads
    rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) (SqrtOneSubDivLaw.complex E)⟩

end slit

end OSR.Rubi
