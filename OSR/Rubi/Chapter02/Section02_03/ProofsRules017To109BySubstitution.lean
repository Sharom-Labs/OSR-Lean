module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Toolkit.ExponentialRules
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LinearCombinationFunctions
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: rules with a substitution -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F' : Expr}

theorem Section02_03.ne_zero_of_ne_zero_or_inv_defined (K : PowerDerivativeLaws I P) {u : 𝕜} (h : ¬u = 0 ∨ P.powDefined u (-1)) : u ≠ 0 :=
  h.elim id (K.ne_zero _ _)

theorem Section02_03.mul_ne_zero_of_ne_zero_or_inv_defined (K : PowerDerivativeLaws I P) {u v : 𝕜}
    (h : (¬u = 0 ∧ ¬v = 0) ∨ P.powDefined (u * v) (-1)) : u * v ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)

/-- The substitution `y = √(d + e x)/√(f + g x)` for a quadratic polynomial with the zeros of
`d + e x` and `f + g x`. -/
theorem Section02_03.hasStrictDerivAt_sqrt_linear_div_sqrt_linear (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) {A B C d e f g t : 𝕜}
    (hA : C * d * f + -(A * e * g) = 0) (hB : B * e * g + -(C * (e * f + d * g)) = 0) (hC : ¬C = 0)
    (hD : ¬e * f + -(d * g) = 0)
    (hF : ∀ᶠ v in 𝓝 t, I.rootDefined (d + e * v) 2 ∧ I.rootDefined (f + g * v) 2 ∧
      (¬A + B * v + C * v ^ 2 = 0 ∨ P.powDefined (A + B * v + C * v ^ 2) (-1))) :
    ∃ y', HasStrictDerivAt (fun v => I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹) y' t ∧ y' ≠ 0 ∧
      2 * e * g * (C * (e * f + -(d * g)))⁻¹ *
        ((I.root (d + e * t) 2 * (I.root (f + g * t) 2)⁻¹)⁻¹ * y') = (A + B * t + C * t ^ 2)⁻¹ ∧
      ∀ᶠ v in 𝓝 t, I.root (d + e * v) 2 ≠ 0 ∧ I.root (f + g * v) 2 ≠ 0 := by
  have he : e ≠ 0 := by
    rintro rfl
    have h1 : C * (d * g) = 0 := by linear_combination -hB
    exact hD (by linear_combination -((mul_eq_zero.1 h1).resolve_left hC))
  have hg : g ≠ 0 := by
    rintro rfl
    have h1 : C * (e * f) = 0 := by linear_combination -hB
    exact hD (by linear_combination ((mul_eq_zero.1 h1).resolve_left hC))
  have hq : ∀ v, C * ((d + e * v) * (f + g * v)) = e * g * (A + B * v + C * v ^ 2) := fun v => by
    linear_combination hA - v * hB
  have hr : ∀ v, I.rootDefined (d + e * v) 2 ∧ I.rootDefined (f + g * v) 2 ∧
      (¬A + B * v + C * v ^ 2 = 0 ∨ P.powDefined (A + B * v + C * v ^ 2) (-1)) →
        d + e * v ≠ 0 ∧ f + g * v ≠ 0 := fun v h => by
    have h1 : C * ((d + e * v) * (f + g * v)) ≠ 0 := by
      rw [hq]
      exact mul_ne_zero (mul_ne_zero he hg) (ne_zero_of_ne_zero_or_inv_defined K h.2.2)
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h1)
  have hs : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root u 2 ≠ 0 := fun u h h1 h2 =>
    h1 (by rw [← Q.sq _ h, h2]; ring)
  have h0 := hF.self_of_nhds
  obtain ⟨hu, hw⟩ := hr t h0
  have hU := hs _ h0.1 hu
  have hW := hs _ h0.2.1 hw
  have k1 := Q.sq _ h0.1
  have k2 := Q.sq _ h0.2.1
  have s1 := hasStrictDerivAt_root_of_eventually_defined Q (hF.mono fun v h => ⟨h.1, (hr v h).1⟩) (hasStrictDerivAt_affine d e t) he
  have s2 := hasStrictDerivAt_root_of_eventually_defined Q (hF.mono fun v h => ⟨h.2.1, (hr v h).2⟩) (hasStrictDerivAt_affine f g t) hg
  have hy : ∀ U W : 𝕜, U ≠ 0 → W ≠ 0 → U ^ 2 = d + e * t → W ^ 2 = f + g * t →
      e * 2⁻¹ * U⁻¹ * W⁻¹ + U * (-(g * 2⁻¹ * W⁻¹) / W ^ 2) =
        (e * f + -(d * g)) / (2 * U * W ^ 3) := fun U W h1 h2 h3 h4 => by
    field_simp
    linear_combination e * h4 - g * h3
  refine ⟨_, (s1.mul (hasStrictDerivAt_inv_of_ne_zero s2 hW)).congr_deriv (hy _ _ hU hW k1 k2), div_ne_zero hD (by simp [hU, hW]), ?_,
    hF.mono fun v h => ⟨hs _ h.1 (hr v h).1, hs _ h.2.1 (hr v h).2⟩⟩
  have h1 := ne_zero_of_ne_zero_or_inv_defined K h0.2.2
  have h2 : C * (I.root (d + e * t) 2 ^ 2 * I.root (f + g * t) 2 ^ 2) =
      e * g * (A + B * t + C * t ^ 2) := by rw [k1, k2, hq]
  have h3 : (A + B * t + C * t ^ 2)⁻¹ =
      e * g * (C * (I.root (d + e * t) 2 ^ 2 * I.root (f + g * t) 2 ^ 2))⁻¹ := by
    rw [h2]
    field_simp
  rw [h3]
  generalize e * f + -(d * g) = D at *
  field_simp

/-- RUBI 2.3 #15 -/
theorem rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.conditions rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.body rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.result rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.integrals
      rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨rfl, hd, hm⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have key : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) (m + 1) ∧
      P.pow (c + d * v) (2 * (m + 1)) = P.pow (c + d * v) (m + 1) ^ 2 := by
    intro v hv
    have := (A.mul_int _ _ 2 (K.defined_add_one hv)).2
    refine ⟨K.defined_add_one hv, ?_⟩
    rw [show 2 * (m + 1) = (m + 1) * ((2 : ℤ) : 𝕜) by push_cast; ring, this]
    norm_cast
  have h0 := key t hF.self_of_nhds.1
  have hu := K.ne_zero _ _ h0.1
  refine ⟨fun _ => (d * (m + 1))⁻¹, _, _, hasStrictDerivAt_powerExtension_comp K (hasStrictDerivAt_affine c d t) h0.1, ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · have := A.ne_zero _ _ h0.1
    simp [hm1, hd, hu, this]
  · rw [h0.2, K.pow_add_one m hu]
    field_simp
  · have h2 := key v h.1
    have h3 := h.2.2
    rw [h2.2] at h3
    simp [h2.1, h3, hd, hm1]

/-- RUBI 2.3 #31 -/
theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.conditions rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.body rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.result rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.integrals
      rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h at *
  obtain ⟨hde, hf, hD⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := Section02_03.ne_zero_of_ne_zero_or_inv_defined K h0.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hf] using hde
    simp [this] at hu
  have hz : ∀ v, e + f * v = f / d * (c + d * v) := fun v => by
    field_simp
    linear_combination hde
  have hG : g + h * t ≠ 0 := right_ne_zero_of_mul (Section02_03.mul_ne_zero_of_ne_zero_or_inv_defined K h0.2)
  have hx : ∀ v, c + d * v ≠ 0 → a + -(b * h * (d * g + -(c * h))⁻¹) +
      d * b * ((g + h * v) * (c + d * v)⁻¹) * (d * g + -(c * h))⁻¹ = a + b * (c + d * v)⁻¹ :=
    fun v hv => by
      generalize hE : d * g + -(c * h) = D at *
      field_simp
      rw [← hE]
      ring
  refine ⟨fun _ => -(d * (f * (d * g + -(c * h)))⁻¹), fun v => (g + h * v) * (c + d * v)⁻¹, _,
    (hasStrictDerivAt_affine g h t).mul (hasStrictDerivAt_inv_of_ne_zero (hasStrictDerivAt_affine c d t) hu), ?_,
    hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show h * (c + d * t)⁻¹ + (g + h * t) * (-d / (c + d * t) ^ 2) =
      -(d * g + -(c * h)) / (c + d * t) ^ 2 by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 hD) (pow_ne_zero _ hu)
  · beta_reduce
    rw [hx t hu, hz]
    generalize P.pow F _ = V
    generalize hE : d * g + -(c * h) = D at *
    field_simp
    rw [← hE]
    ring
  · filter_upwards [hF] with v h1
    have h2 := Section02_03.ne_zero_of_ne_zero_or_inv_defined K h1.1.1
    have h3 : g + h * v ≠ 0 := right_ne_zero_of_mul (Section02_03.mul_ne_zero_of_ne_zero_or_inv_defined K h1.2)
    have h4 := h1.1.2
    simp [hx v h2, h2, h3, h4, hf, hD]

/-- RUBI 2.3 #36 -/
theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.conditions rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.body rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.result rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.integrals
      rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "j" = j at *
  obtain ⟨hdg, hh, hD⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := Section02_03.ne_zero_of_ne_zero_or_inv_defined K h0.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hh] using hdg
    simp [this] at hu
  have hz : ∀ v, g + h * v = h / d * (c + d * v) := fun v => by
    field_simp
    linear_combination hdg
  have hG : i + j * t ≠ 0 := right_ne_zero_of_mul (Section02_03.mul_ne_zero_of_ne_zero_or_inv_defined K h0.2)
  have hx : ∀ v, c + d * v ≠ 0 → e + f * (b * i + -(a * j)) * (d * i + -(c * j))⁻¹ +
      (a * d + -(b * c)) * f * ((i + j * v) * (c + d * v)⁻¹) * (d * i + -(c * j))⁻¹ =
        e + f * (a + b * v) * (c + d * v)⁻¹ := fun v hv => by
      generalize hE : d * i + -(c * j) = D at *
      field_simp
      rw [← hE]
      ring
  refine ⟨fun _ => -(d * (h * (d * i + -(c * j)))⁻¹), fun v => (i + j * v) * (c + d * v)⁻¹, _,
    (hasStrictDerivAt_affine i j t).mul (hasStrictDerivAt_inv_of_ne_zero (hasStrictDerivAt_affine c d t) hu), ?_,
    hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show j * (c + d * t)⁻¹ + (i + j * t) * (-d / (c + d * t) ^ 2) =
      -(d * i + -(c * j)) / (c + d * t) ^ 2 by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 hD) (pow_ne_zero _ hu)
  · beta_reduce
    rw [hx t hu, hz]
    generalize P.pow F _ = V
    generalize hE : d * i + -(c * j) = D at *
    field_simp
    rw [← hE]
    ring
  · filter_upwards [hF] with v h1
    have h2 := Section02_03.ne_zero_of_ne_zero_or_inv_defined K h1.1.1
    have h3 : i + j * v ≠ 0 := right_ne_zero_of_mul (Section02_03.mul_ne_zero_of_ne_zero_or_inv_defined K h1.2)
    have h4 := h1.1.2
    simp [hx v h2, h2, h3, h4, hh, hD]

/-- RUBI 2.3 #48 -/
theorem rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.conditions rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.body rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.result rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.integrals
      rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "p" = p at *
  obtain ⟨hd, he, hn, h1⟩ := hcs
  have hl : HasStrictDerivAt (fun v => e * (c + d * v)) (e * d) t :=
    (hasStrictDerivAt_affine c d t).const_mul e
  have h0 := hF.self_of_nhds
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero hl.hasDerivAt (by simp [he, hd]) (hF.mono fun _ h => h.1.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := IsExponentialBase.pow_ne_zero C hX (e * (c + d * t))
  have h3 := A.ne_zero _ _ h0.1.2
  refine ⟨fun _ => (d * e * n * I.ln F)⁻¹, _, _, hasStrictDerivAt_powerExtension_comp K (IsExponentialBase.hasStrictDerivAt_pow C hX hl) h0.1.2,
    ?_, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hn, h2, h3, hL, he, hd]
  · field_simp
  · simp [h, hX.1, he, hd, hn, hL]

/-- RUBI 2.3 #79 -/
theorem rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule094LogOfBinomialInExpSubstitution.conditions rubi02_03Rule094LogOfBinomialInExpSubstitution.body rubi02_03Rule094LogOfBinomialInExpSubstitution.result rubi02_03Rule094LogOfBinomialInExpSubstitution.integrals
      rubi02_03Rule094LogOfBinomialInExpSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule094LogOfBinomialInExpSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hd, he, hn, h1⟩ := hcs
  have hl : HasStrictDerivAt (fun v => e * (c + d * v)) (e * d) t :=
    (hasStrictDerivAt_affine c d t).const_mul e
  have h0 := hF.self_of_nhds
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero hl.hasDerivAt (by simp [he, hd]) (hF.mono fun _ h => h.1.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := IsExponentialBase.pow_ne_zero C hX (e * (c + d * t))
  have h3 := A.ne_zero _ _ h0.1.2
  refine ⟨fun _ => (d * e * n * I.ln F)⁻¹, _, _, hasStrictDerivAt_powerExtension_comp K (IsExponentialBase.hasStrictDerivAt_pow C hX hl) h0.1.2,
    ?_, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hn, h2, h3, hL, he, hd]
  · field_simp
  · simp [h, hX.1, he, hd, hn, hL, A.ne_zero _ _ h.1.2]

/-- RUBI 2.3 #103 -/
theorem rubi02_03Rule100FunctionOfExpSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule100FunctionOfExpSubstitution.conditions rubi02_03Rule100FunctionOfExpSubstitution.body rubi02_03Rule100FunctionOfExpSubstitution.result rubi02_03Rule100FunctionOfExpSubstitution.integrals
      rubi02_03Rule100FunctionOfExpSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule100FunctionOfExpSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨hb, -, h1⟩ := hcs
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero (hasStrictDerivAt_affine a b t).hasDerivAt hb
    (hF.mono fun _ h => h.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := IsExponentialBase.pow_ne_zero C hX (a + b * t)
  refine ⟨fun _ => (b * I.ln F)⁻¹, _, _, IsExponentialBase.hasStrictDerivAt_pow C hX (hasStrictDerivAt_affine a b t), ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [h2, hL, hb]
  · field_simp
  · simp [h, hX.1, hb, hL, IsExponentialBase.pow_ne_zero C hX (a + b * v)]

/-- RUBI 2.3 #69 -/
theorem rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (hP : ∀ u p, P.powDefined u p → I.lnDefined u → P.pow u p = I.exp (p * I.ln u))
    (O : IsRestrictionOffBranchCuts I P rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.conditions F' rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.result rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.integrals
      rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "n" = n at *
  obtain ⟨he, hn, hL⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.1.1
  have hY := hasStrictDerivAt_ln_const_mul_linear_pow K C h0.1.1.1 h0.2
  have hW : ∀ v, HasDifferentiableLogarithmAt I P (c * P.pow (d + e * v) n) → P.powDefined (c * P.pow (d + e * v) n) n⁻¹ ∧
      P.pow (c * P.pow (d + e * v) n) n⁻¹ = I.exp (I.ln (c * P.pow (d + e * v) n) * n⁻¹) :=
    fun v h => h.1.2 _
  have hE := hasDerivAt_fun_comp (C.exp _) (hY.hasDerivAt.mul_const n⁻¹)
  refine ⟨fun v => (d + e * v) * (e * n * I.exp (I.ln (c * P.pow (d + e * v) n) * n⁻¹))⁻¹, _, _, hY, ?_,
    ((hasStrictDerivAt_affine d e t).hasDerivAt.fun_mul ((hE.const_mul (e * n)).fun_inv ?_)).congr_deriv ?_,
    ?_, hF.mono fun v h => ?_⟩
  · simp [he, hn, hu]
  · simp [he, hn, C.exp_ne]
  · have := C.exp_ne (I.ln (c * P.pow (d + e * t) n) * n⁻¹)
    field_simp
    ring
  · beta_reduce
    rw [hP _ _ h0.1.2 hL]
    generalize I.ln (c * P.pow (d + e * t) n) = y
    have h1 : I.exp (a * f * I.ln F + y * n⁻¹ + b * f * I.ln F * y ^ 2) =
        I.exp (f * (a + b * y ^ 2) * I.ln F) * I.exp (y * n⁻¹) := by
      rw [← C.exp_add]
      congr 1
      ring
    rw [h1]
    have := C.exp_ne (y * n⁻¹)
    generalize I.exp (y * n⁻¹) = E at *
    field_simp
  · have h1 := hW v h.2
    have h2 := C.exp_ne (I.ln (c * P.pow (d + e * v) n) * n⁻¹)
    rw [h1.2]
    simp [h1.1, h.1.1, he, hn, hL, h2]

/-- RUBI 2.3 #70 -/
theorem rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (hP : ∀ u p, P.powDefined u p → I.lnDefined u → P.pow u p = I.exp (p * I.ln u))
    (O : IsRestrictionOffBranchCuts I P rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.conditions F' rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.result rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.integrals
      rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨heg, he, hh, hn, hL⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.2.1.1
  have hG := K.ne_zero _ _ h0.1.1
  have hGu : g + h * t = h / e * (d + e * t) := by
    field_simp
    linear_combination heg
  have hY := hasStrictDerivAt_ln_const_mul_linear_pow K C h0.1.2.1.1 h0.2
  have hW : ∀ v, HasDifferentiableLogarithmAt I P (c * P.pow (d + e * v) n) →
      P.powDefined (c * P.pow (d + e * v) n) ((m + 1) * n⁻¹) ∧
        P.pow (c * P.pow (d + e * v) n) ((m + 1) * n⁻¹) =
          I.exp (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹)) :=
    fun v h => h.1.2 _
  have hE := hasDerivAt_fun_comp (C.exp _) (hY.hasDerivAt.mul_const ((m + 1) * n⁻¹))
  refine ⟨fun v => P.pow (g + h * v) (m + 1) *
      (h * n * I.exp (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹)))⁻¹, _, _, hY, ?_,
    ((hasDerivAt_linear_pow_div K (K.defined_add_one h0.1.1)).fun_mul
      ((hE.const_mul (h * n)).fun_inv ?_)).congr_deriv ?_, ?_, hF.mono fun v h => ?_⟩
  · simp [he, hn, hu]
  · simp [hh, hn, C.exp_ne]
  · have := C.exp_ne (I.ln (c * P.pow (d + e * t) n) * ((m + 1) * n⁻¹))
    rw [hGu]
    field_simp
    ring
  · beta_reduce
    rw [hP _ _ h0.1.2.2 hL, K.pow_add_one _ hG]
    generalize I.ln (c * P.pow (d + e * t) n) = y
    have h1 : I.exp (a * f * I.ln F + (m + 1) * y * n⁻¹ + b * f * I.ln F * y ^ 2) =
        I.exp (f * (a + b * y ^ 2) * I.ln F) * I.exp (y * ((m + 1) * n⁻¹)) := by
      rw [← C.exp_add]
      congr 1
      ring
    rw [h1]
    have := C.exp_ne (y * ((m + 1) * n⁻¹))
    generalize I.exp (y * ((m + 1) * n⁻¹)) = E at *
    generalize P.pow (g + h * t) m = V
    rw [hGu]
    field_simp
  · have h1 := hW v h.2
    have h2 := C.exp_ne (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹))
    rw [h1.2]
    simp [h1.1, h.1.2.1, K.defined_add_one h.1.1, hh, hn, hL, h2]

/-- RUBI 2.3 #86 -/
theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.conditions rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.body rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.result rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.integrals
      rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨hA, hB, hC, hD⟩ := hcs
  obtain ⟨y', hy, hy0, hk, hv⟩ := Section02_03.hasStrictDerivAt_sqrt_linear_div_sqrt_linear K Q hA hB hC hD (hF.mono fun _ h =>
    ⟨h.1.1.1.1, h.1.1.1.2.1, h.2⟩)
  refine ⟨fun _ => 2 * e * g * (C * (e * f + -(d * g)))⁻¹, _, y', hy, hy0, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [← hk, mul_assoc c]
    ring
  · filter_upwards [hF, hv] with v h1 h2
    have h3 := h1.1.1.2
    have h4 := h1.1.2
    rw [mul_assoc c] at h3 h4
    simp [h1.1.1.1, h2, h3, h4, hC, hD]

/-- RUBI 2.3 #87 -/
theorem rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.conditions rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.body rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.result rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.integrals
      rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hA, hB, hC, hD⟩ := hcs
  obtain ⟨y', hy, hy0, hk, hv⟩ := Section02_03.hasStrictDerivAt_sqrt_linear_div_sqrt_linear K Q (B := 0) hA (by linear_combination -C * hB) hC hD (hF.mono fun _ h =>
    ⟨h.1.1.1.1, h.1.1.1.2.1, by simpa using h.2⟩)
  refine ⟨fun _ => 2 * e * g * (C * (e * f + -(d * g)))⁻¹, _, y', hy, hy0, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show A + C * t ^ 2 = A + 0 * t + C * t ^ 2 by ring, ← hk, mul_assoc c]
    ring
  · filter_upwards [hF, hv] with v h1 h2
    have h3 := h1.1.1.2
    have h4 := h1.1.2
    rw [mul_assoc c] at h3 h4
    simp [h1.1.1.1, h2, h3, h4, hC, hD]

/-! ### The theorems over ℝ and ℂ -/

theorem rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution_holds_real : rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution_holds_complex : rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_real : rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_complex : rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_of_laws PowerDerivativeLaws.complex

theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_real : rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex : rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_of_laws PowerDerivativeLaws.complex

theorem rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_real : rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_complex : rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e"] (by decide) <|
  rubi02_03Rule053ExpPowerTimesPowerOfBinomialInExpSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule100FunctionOfExpSubstitution_holds_real : rubi02_03Rule100FunctionOfExpSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule100FunctionOfExpSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule100FunctionOfExpSubstitution.heads], fun E _ =>
    rubi02_03Rule100FunctionOfExpSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)⟩

theorem rubi02_03Rule100FunctionOfExpSubstitution_holds_complex : rubi02_03Rule100FunctionOfExpSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule100FunctionOfExpSubstitution.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule100FunctionOfExpSubstitution.heads], fun E _ =>
    rubi02_03Rule100FunctionOfExpSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)⟩

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_real : rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws PowerDerivativeLaws.real (SquareRootLaws.real .none)

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_complex : rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws PowerDerivativeLaws.complex (SquareRootLaws.complex .none)

theorem rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_real : rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real (SquareRootLaws.real .none)

theorem rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_complex : rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex (SquareRootLaws.complex .none)

theorem rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_real : rubi02_03Rule094LogOfBinomialInExpSubstitution.HoldsForAllExponents .real :=
  rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_complex : rubi02_03Rule094LogOfBinomialInExpSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e"] (by decide) <|
  rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real : rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads], fun E _ => rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionLawsNearPoint.realWithHeads E).pow_exp
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution, DefinedWithPowers] at h
      exact h.1.1.2)⟩

theorem rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex : rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["f"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionLawsNearPoint.complexWithHeads E).pow_exp (.complex E _ _)⟩⟩

theorem rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real : rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads], fun E _ => rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (InverseFunctionLawsNearPoint.realWithHeads E).pow_exp
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution, DefinedWithPowers] at h
      exact h.2.1.1.2)⟩

theorem rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex : rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.HoldsForAllExponentsWithHeads rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["f"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (InverseFunctionLawsNearPoint.complexWithHeads E).pow_exp (.complex E _ _)⟩⟩

end OSR.Rubi
