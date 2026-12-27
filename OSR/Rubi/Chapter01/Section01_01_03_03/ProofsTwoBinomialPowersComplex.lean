module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules008To009
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialHypergeometric
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Range

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomialCutSample (s : String) : ℂ :=
  if s = "a" then -1 else if s = "b" ∨ s = "n" then 2 else if s = "p" then 1 / 2 else if s = "q" then -2 else 1

private theorem half_cut_sample_not_integer (j : ℤ) : (1 / 2 : ℂ) ≠ j := by
  intro h
  have he : (1 : ℂ) = (j : ℂ) * 2 := (div_eq_iff (by norm_num)).1 h
  have hj : (1 : ℤ) = j * 2 := by exact_mod_cast he
  omega

/-- At `a = -1`, `b = 2`, `c = d = 1`, `p = 1/2`, `q = -2` and `x = 1`,
the two binomial bases are positive but the newly introduced power has base `-1/2`. -/
theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads rubi01_01_03_03Rule009TwoBinomialPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) binomialCutSample c := by
    norm_num [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, binomialCutSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  have hA : ContinuousAt (fun x : ℂ => -1 + 2 * x ^ 2) 1 := by fun_prop
  have hC : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 := by fun_prop
  have nA := hA (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => -1 + 2 * x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
  have nC := hC (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => 1 + x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomialCutSample "x" x)
      rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.body := by
    have ns : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
    filter_upwards [ns, nA, nC] with x hs hx hy
    change -1 + 2 * x ^ 2 ∈ Complex.slitPlane at hx
    change 1 + x ^ 2 ∈ Complex.slitPlane at hy
    simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, binomialCutSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, hs, hx, hy]
  have bad := (h.2 E hE binomialCutSample hc 1 hF).1.self_of_nhds
  norm_num [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, binomialCutSample,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, half_cut_sample_not_integer] at bad

private def resonantBinomialSample (s : String) : ℂ :=
  if s = "n" ∨ s = "p" then -1 else if s = "b" then 2 else 1

/-- With `n = p = -1`, `q = 1`, `a = c = d = 1`, `b = 2`, and `x = 1`,
the integrand is regular but the printed head has lower parameter zero. -/
theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads rubi01_01_03_03Rule008TwoBinomialPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE
  have hc : ∀ c ∈ rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) resonantBinomialSample c := by
    norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  have hA : ContinuousAt (fun v : ℂ => 1 + 2 * v⁻¹) 1 := by fun_prop (disch := norm_num)
  have hC : ContinuousAt (fun v : ℂ => 1 + v⁻¹) 1 := by fun_prop (disch := norm_num)
  have ns : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have nA := hA (Complex.isOpen_slitPlane.mem_nhds (show (fun v : ℂ => 1 + 2 * v⁻¹) 1 ∈ Complex.slitPlane by norm_num))
  have nC := hC (Complex.isOpen_slitPlane.mem_nhds (show (fun v : ℂ => 1 + v⁻¹) 1 ∈ Complex.slitPlane by norm_num))
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update resonantBinomialSample "x" x)
      rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body := by
    filter_upwards [ns, nA, nC] with x hx hy hz
    change 1 + 2 * x⁻¹ ∈ Complex.slitPlane at hy
    change 1 + x⁻¹ ∈ Complex.slitPlane at hz
    simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one, hx, hy, hz]
  have bad := (h.2 E hE resonantBinomialSample hc 1 hF).1.self_of_nhds
  have hneg : IsNonpositiveInteger (-1 : ℂ) := ⟨1, by norm_num⟩
  norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, H.dom, Hypergeometric2F1Domain, hneg,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, Complex.cpow_neg_one] at bad
  have badDom := (H.dom (-1) 1 0 (-(1 / 2))).1 bad
  norm_num [Hypergeometric2F1Domain, hneg] at badDom

theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedForm_not_holds_with_principal_values :
    ¬CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads rubi01_01_03_03Rule008TwoBinomialPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE
  have hc : ∀ c ∈ rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) resonantBinomialSample c := by
    norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  have hA : ContinuousAt (fun v : ℂ => 1 + 2 * v⁻¹) 1 := by fun_prop (disch := norm_num)
  have hC : ContinuousAt (fun v : ℂ => 1 + v⁻¹) 1 := by fun_prop (disch := norm_num)
  have ns : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have nA := hA (Complex.isOpen_slitPlane.mem_nhds (show (fun v : ℂ => 1 + 2 * v⁻¹) 1 ∈ Complex.slitPlane by norm_num))
  have nC := hC (Complex.isOpen_slitPlane.mem_nhds (show (fun v : ℂ => 1 + v⁻¹) 1 ∈ Complex.slitPlane by norm_num))
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update resonantBinomialSample "x" x)
      rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body := by
    filter_upwards [ns, nA, nC] with x hx hy hz
    change 1 + 2 * x⁻¹ ∈ Complex.slitPlane at hy
    change 1 + x⁻¹ ∈ Complex.slitPlane at hz
    simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one, hx, hy, hz]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE resonantBinomialSample (by constants_off_cuts [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample]) hc 1 hF).1.self_of_nhds
  have hneg : IsNonpositiveInteger (-1 : ℂ) := ⟨1, by norm_num⟩
  norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, resonantBinomialSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, H.dom, Hypergeometric2F1Domain, hneg,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, Complex.cpow_neg_one] at bad
  have badDom := (H.dom (-1) 1 0 (-(1 / 2))).1 bad
  norm_num [Hypergeometric2F1Domain, hneg] at badDom

def binomialPairCut : Expr :=
  let X := Expr.pow (.var "x") (.var "n")
  .app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") X)))
    (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") X))) (.int (-1)))

def binomialPairNonresonance : Condition :=
  let r := Expr.pow (.var "n") (.int (-1))
  .or (.nint r) (.gt r (.int 0))

private theorem complex_power_eq {E : HeadInterpretation ℂ} (w r : ℂ) :
    (PowerExtension.complexWithHeads E).pow w r = w ^ r := rfl

private theorem binomial_pair_body_domains {E : HeadInterpretation ℂ} {env : String → ℂ} {v : ℂ}
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body) :
    (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
    (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * v ^ env "n") (env "p") ∧
    (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * v ^ env "n") (env "q") := by
  simpa [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, complex_power_eq, and_assoc, and_left_comm] using h

private theorem binomial_pair_cut_thin {E : HeadInterpretation ℂ} {cs : List Condition}
    (ha : .ne (.var "a") (.int 0) ∈ cs) (hc : .ne (.var "c") (.int 0) ∈ cs)
    (hn : .ne (.var "n") (.int 0) ∈ cs)
    (hD : rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions[0] ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body [binomialPairCut] := by
  apply branchCutsAreThin_of_hasNonzeroDerivativeNear
  intro env hcs t hF e he
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have ha0 := ne_zero_of_conditionHoldsWithPowers hcs "a" ha
  have hc0 := ne_zero_of_conditionHoldsWithPowers hcs "c" hc
  have hn0 := ne_zero_of_conditionHoldsWithPowers hcs "n" hn
  have hD0 := hcs _ hD
  simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, neg_mul] at hD0
  let X := fun v : ℂ => v ^ env "n"
  have hX : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
    hF.mono fun v hv => (binomial_pair_body_domains hv).1
  have hC : ∀ᶠ v in 𝓝 t, env "c" + env "d" * X v ≠ 0 :=
    hF.mono fun v hv => K.ne_zero _ _ (binomial_pair_body_domains hv).2.2
  refine ⟨?_, ?_⟩
  · filter_upwards [hX, hC] with v hv hCv
    simpa [binomialPairCut, DefinedWithPowers, evalWithPowers, ha0, X, complex_power_eq, hCv] using hv
  · refine ((((HasNonzeroDerivativeNear.var t).pow hn0 hX).comp (g := fun w => (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
      (g' := fun w => (env "b" * env "c" + -(env "a" * env "d")) * (env "c" + env "d" * w)⁻¹ ^ 2)
      (hC.mono fun v hv => ⟨?_, mul_ne_zero hD0 (pow_ne_zero _ (inv_ne_zero hv))⟩)).const_mul
        (mul_ne_zero hc0 (inv_ne_zero ha0))).congr fun v => ?_
    · have h1 := ((hasDerivAt_id' (X v)).const_mul (env "b")).const_add (env "a")
      have h2 := (((hasDerivAt_id' (X v)).const_mul (env "d")).const_add (env "c")).fun_inv hv
      refine (h1.fun_mul h2).congr_deriv ?_
      dsimp only [X] at hv ⊢
      field_simp [hv]
      ring
    · simp [binomialPairCut, evalWithPowers, K.pow_neg_one, X, complex_power_eq]
      ring

/-- For the nonterminating series, the reciprocal exponent must not be a pole
and `1-z` must avoid the head cut. -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_03Rule008TwoBinomialPowersClosedForm with
    id := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.id ++ "AwayFromBranchCuts"
    conditions := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions ++ [binomialPairNonresonance]
    offCutComplex := [binomialPairCut] }

def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads

theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.heads
      rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · apply binomial_pair_cut_thin <;>
      simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm]
  · intro env hcs t hF
    let K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.heads,
      rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE
    have hcs' : ∀ c ∈ rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c :=
      fun c h => hcs c (List.mem_append_left _ h)
    obtain ⟨-, k, hk⟩ := hcs' (.int (.var "p")) (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm])
    have hp : env "p" = k := (intValue?_eq_some_iff _ _).1 hk
    have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm])
    have hn := ne_zero_of_conditionHoldsWithPowers hcs' "n" (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm])
    have hq := hcs' _ (show rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
    simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hp] at hq
    have hr := hcs binomialPairNonresonance (List.mem_append_right _ List.mem_cons_self)
    have hr' : ¬IsNonpositiveInteger (env "n")⁻¹ := by
      apply H.not_isNonpositiveInteger_of_ne_intCast_or_pos
      simp [binomialPairNonresonance, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hn] at hr
      exact hr.imp (fun h j hj => h j ((intValue?_eq_some_iff _ _).2 hj)) id
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body [binomialPairCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, en : env "n" = n, eq : env "q" = q at *
    let X := fun v : ℂ => v ^ n
    let A := fun v : ℂ => a + b * X v
    let C := fun v : ℂ => c + d * X v
    let B := fun v => c * A v / (a * C v)
    let z := fun v => -(b * c - a * d) * X v / (a * C v)
    have near : ∀ᶠ v in 𝓝 t,
        (PowerExtension.complexWithHeads E).powDefined v n ∧
        (PowerExtension.complexWithHeads E).powDefined (C v) q ∧ B v ∈ Complex.slitPlane := by
      filter_upwards [hF] with v ⟨hbody, _, hcut⟩
      have h := binomial_pair_body_domains hbody
      simp only [ec, ed, en, eq] at h
      simp [binomialPairCut, evalWithPowers, K.pow_neg_one, complex_power_eq, ea, eb, ec, ed, en] at hcut
      exact ⟨h.1, h.2.2, by simpa [B, A, C, X, div_eq_mul_inv] using hcut⟩
    have hq' : (k : ℂ) + q + 1 = -n⁻¹ := by
      apply (mul_left_cancel₀ hn)
      rw [mul_neg, mul_inv_cancel₀ hn]
      linear_combination hq
    have heZ (v : ℂ) : (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = z v := by
      simp only [z, C, X, div_eq_mul_inv, mul_inv_rev]; ring
    have hk1 : (k : ℂ) + 1 = ((k + 1 : ℤ) : ℂ) := by push_cast; rfl
    have hk2 : (PowerExtension.complexWithHeads E).powDefined c ((k : ℂ) + 1) := hk1.symm ▸ K.int_defined _ _ hc
    have hk3 := K.ne_zero _ _ hk2
    refine ⟨?_, ?_⟩
    · filter_upwards [near] with v ⟨hXv, hCv, hBv⟩
      have hC0 : c + d * v ^ n ≠ 0 := K.ne_zero _ _ hCv
      have hC1 : (PowerExtension.complexWithHeads E).powDefined (c + d * v ^ n) n⁻¹ := by
        rw [show n⁻¹ = -(q + (k + 1 : ℤ)) by push_cast; linear_combination hq']
        rcases K.defined_of_eq_add_int (k + 1) hCv rfl with h | ⟨h, j, hj⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, -j, by rw [hj, Int.cast_neg]⟩
      have hd1 : (PowerExtension.complexWithHeads E).powDefined a k := K.int_defined _ _ ha
      have hd2 : (PowerExtension.complexWithHeads E).powDefined c ((k + 1 : ℤ) : ℂ) := K.int_defined _ _ hc
      have hd3 := K.ne_zero _ _ hd2
      have hd4 := K.ne_zero _ _ hC1
      have hhead : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) n⁻¹ (-(k : ℂ)) (1 + n⁻¹) (z v) := by
        refine Or.inr ⟨add_comm _ _, hr', Or.inl ?_⟩
        change 1 - z v ∈ Complex.slitPlane
        rw [one_sub_binomial_pair_argument ha hC0]
        exact hBv
      simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts,
        rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        K.pow_neg_one, H.dom, ea, eb, ec, ed, en, hp, eq, heZ, ha, hc, hn, hXv, hC0, hC1, hd1, hk2, hk3, hd4, hhead, complex_power_eq]
    · obtain ⟨hX0, hC0, hB0⟩ := near.self_of_nhds
      obtain ⟨dX, eX⟩ := cpow_euler_derivative hX0
      have main := hasDerivAt_binomial_pair_integral_hypergeometric2F1 (b := b) k ha hc hn hq hr' dX eX hC0 (Or.inl hB0)
      refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, evalWithPowers, evalWithPowers_undefinedOnBranchCutsOf, ea, eb, ec, ed, en, hp, eq]
        change _ = (A t) ^ (k : ℂ) * C t ^ q
        rw [Complex.cpow_intCast]
      · apply Eventually.of_forall
        intro v
        simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers,
          K.pow_neg_one, H.head, ea, eb, ec, ed, en, hp, eq, heZ, add_comm (1 : ℂ) n⁻¹, complex_power_eq]
        rw [show (a * d - b * c) * v ^ n / (a * (c + d * v ^ n)) = z v by simp only [z, C, X]; ring]
        rw [hk1, Complex.cpow_intCast, Complex.cpow_neg]
        ring

/-- For the nonterminating series, the reciprocal exponent must not be a pole
and `1-z` must avoid the head cut. -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_03Rule009TwoBinomialPowersClosedForm with
    id := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.id ++ "AwayFromBranchCuts"
    conditions := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions ++ [binomialPairNonresonance]
    offCutComplex := [binomialPairCut] }

def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads

theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.heads
      rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · apply binomial_pair_cut_thin <;>
      simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm]
  · intro env hcs t hF
    let K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.heads,
      rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads]) hE
    have hcs' : ∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c :=
      fun c h => hcs c (List.mem_append_left _ h)
    have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hn := ne_zero_of_conditionHoldsWithPowers hcs' "n" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hq := hcs' _ (show rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
    simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hq
    have hr := hcs binomialPairNonresonance (List.mem_append_right _ List.mem_cons_self)
    have hr' : ¬IsNonpositiveInteger (env "n")⁻¹ := by
      apply H.not_isNonpositiveInteger_of_ne_intCast_or_pos
      simp [binomialPairNonresonance, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hn] at hr
      exact hr.imp (fun h j hj => h j ((intValue?_eq_some_iff _ _).2 hj)) id
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.body [binomialPairCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, en : env "n" = n, eq : env "q" = q at *
    let X := fun v : ℂ => v ^ n
    let A := fun v : ℂ => a + b * X v
    let C := fun v : ℂ => c + d * X v
    let B := fun v => c * A v / (a * C v)
    let z := fun v => -(b * c - a * d) * X v / (a * C v)
    have near : ∀ᶠ v in 𝓝 t,
        (PowerExtension.complexWithHeads E).powDefined v n ∧
        (PowerExtension.complexWithHeads E).powDefined (A v) (env "p") ∧
        (PowerExtension.complexWithHeads E).powDefined (C v) q ∧ B v ∈ Complex.slitPlane := by
      filter_upwards [hF] with v ⟨hbody, _, hcut⟩
      have h := binomial_pair_body_domains hbody
      simp only [ea, eb, ec, ed, en, eq] at h
      simp [binomialPairCut, evalWithPowers, K.pow_neg_one, complex_power_eq, ea, eb, ec, ed, en] at hcut
      exact ⟨h.1, h.2.1, h.2.2, by simpa [B, A, C, X, div_eq_mul_inv] using hcut⟩
    have eC (v : ℂ) (hv : C v ≠ 0) : 1 - z v = B v := one_sub_binomial_pair_argument ha hv
    have heZ (v : ℂ) : (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = z v := by
      simp only [z, C, X, div_eq_mul_inv, mul_inv_rev]; ring
    have hq' : n⁻¹ + env "p" = -(q + 1) := by
      apply (mul_left_cancel₀ hn)
      rw [mul_neg, mul_add, mul_inv_cancel₀ hn]
      linear_combination hq
    refine ⟨?_, ?_⟩
    · filter_upwards [near] with v ⟨hXv, hAv, hCv, hBv⟩
      have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
      have hC1 : (PowerExtension.complexWithHeads E).powDefined (C v) (n⁻¹ + env "p") := by
        rw [hq']
        rcases K.defined_of_eq_add_int (q := q + 1) 1 hCv (by simp) with h | ⟨h, j, hj⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, -j, by rw [hj, Int.cast_neg]⟩
      have hB1 : (PowerExtension.complexWithHeads E).powDefined (B v) (env "p") := Or.inl hBv
      have hhead : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) n⁻¹ (-(env "p")) (1 + n⁻¹) (z v) :=
        Or.inr ⟨add_comm _ _, hr', Or.inl (by change 1 - z v ∈ Complex.slitPlane; rwa [eC v hC0])⟩
      have eB : c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) = B v := by
        simp only [B, A, C, X, div_eq_mul_inv, mul_inv_rev]
      simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts,
        rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        K.pow_neg_one, H.dom, ea, eb, ec, ed, en, eq, heZ, eB, ha, hc, hn, hXv, show c + d * v ^ n ≠ 0 from hC0,
        show (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ n) (env "p") from hAv,
        show (PowerExtension.complexWithHeads E).powDefined (c + d * v ^ n) (n⁻¹ + env "p") from hC1,
        hB1, show B v ^ env "p" ≠ 0 from Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hBv)), show (c + d * v ^ n) ^ (n⁻¹ + env "p") ≠ 0 from Complex.cpow_ne_zero_iff.mpr (Or.inl hC0),
        hhead, complex_power_eq]
    · obtain ⟨hX0, hA0, hC0, hB0⟩ := near.self_of_nhds
      obtain ⟨dX, eX⟩ := cpow_euler_derivative hX0
      have main := (hasDerivAt_binomial_pair_hypergeometric2F1 (b := b) ha hn hq hr' dX eX hA0 hC0 hB0).div_const c
      refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
      · change c * (A t ^ env "p" * C t ^ q) / c = _
        rw [mul_div_cancel_left₀ _ hc]
        simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, evalWithPowers_undefinedOnBranchCutsOf,
          ea, eb, ec, ed, en, eq, A, C, X, complex_power_eq]
      · filter_upwards [near] with v ⟨_, _, hCv, hBv⟩
        have hCv0 : C v ≠ 0 := K.ne_zero _ _ hCv
        have eB : c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) = B v := by
          simp only [B, A, C, X, div_eq_mul_inv, mul_inv_rev]
        simp [CalculusRule.awayFromBranchCuts, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers,
          K.pow_neg_one, H.head, ea, eb, ec, ed, en, eq, heZ, eB, add_comm (1 : ℂ) n⁻¹, complex_power_eq, hq']
        rw [show (a * d - b * c) * v ^ n / (a * (c + d * v ^ n)) = z v by simp only [z, C, X]; ring]
        rw [eC v hCv0]
        simp only [Complex.cpow_neg, inv_inv, div_eq_mul_inv]
        rw [show -1 + -q = -(q + 1) by ring, Complex.cpow_neg, inv_inv]
        ring

/-- Positive integral `p` terminates the series; use the integer-power prefactor
so the branch cut of the printed ratio power is not needed. -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating : CalculusRule :=
  { rubi01_01_03_03Rule009TwoBinomialPowersClosedForm with
    id := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.id ++ "Terminating"
    result := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.result
    conditions := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions ++ [binomialPairNonresonance, .int (.var "p"), .gt (.var "p") (.int 0)] }

def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating.heads : List HeadSemantics :=
  rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads

theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating.heads
      rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating .complex := by
    refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
    let K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating.heads,
      rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads]) hE
    have hcs' : ∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c :=
      fun c h => hcs c (List.mem_append_left _ h)
    obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (List.mem_append_right _ (by simp))
    have hp : env "p" = k := (intValue?_eq_some_iff _ _).1 hk
    have hpos := hcs (.gt (.var "p") (.int 0)) (List.mem_append_right _ (by simp))
    have hk0 : 0 ≤ k := by
      have h : (0 : ℝ) < k := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, hp,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hpos
      exact_mod_cast h.le
    have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hn := ne_zero_of_conditionHoldsWithPowers hcs' "n" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
    have hq := hcs' _ (show rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
    simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hp] at hq
    have hr := hcs binomialPairNonresonance (List.mem_append_right _ List.mem_cons_self)
    have hr' : ¬IsNonpositiveInteger (env "n")⁻¹ := by
      apply H.not_isNonpositiveInteger_of_ne_intCast_or_pos
      simp [binomialPairNonresonance, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hn] at hr
      exact hr.imp (fun h j hj => h j ((intValue?_eq_some_iff _ _).2 hj)) id
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, en : env "n" = n, eq : env "q" = q at *
    let X := fun v : ℂ => v ^ n
    let A := fun v : ℂ => a + b * X v
    let C := fun v : ℂ => c + d * X v
    let z := fun v => -(b * c - a * d) * X v / (a * C v)
    have near : ∀ᶠ v in 𝓝 t,
        (PowerExtension.complexWithHeads E).powDefined v n ∧
        (PowerExtension.complexWithHeads E).powDefined (C v) q := by
      filter_upwards [hF] with v hbody
      have h := binomial_pair_body_domains hbody
      simp only [ec, ed, en, eq] at h
      exact ⟨h.1, h.2.2⟩
    have hq' : (k : ℂ) + q + 1 = -n⁻¹ := by
      apply (mul_left_cancel₀ hn)
      rw [mul_neg, mul_inv_cancel₀ hn]
      linear_combination hq
    have heZ (v : ℂ) : (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = z v := by
      simp only [z, C, X, div_eq_mul_inv, mul_inv_rev]; ring
    have hk1 : (k : ℂ) + 1 = ((k + 1 : ℤ) : ℂ) := by push_cast; rfl
    have hk2 : (PowerExtension.complexWithHeads E).powDefined c ((k : ℂ) + 1) := hk1.symm ▸ K.int_defined _ _ hc
    have hk3 := K.ne_zero _ _ hk2
    refine ⟨?_, ?_⟩
    · filter_upwards [near] with v ⟨hXv, hCv⟩
      have hC0 : c + d * v ^ n ≠ 0 := K.ne_zero _ _ hCv
      have hC1 : (PowerExtension.complexWithHeads E).powDefined (c + d * v ^ n) n⁻¹ := by
        rw [show n⁻¹ = -(q + (k + 1 : ℤ)) by push_cast; linear_combination hq']
        rcases K.defined_of_eq_add_int (k + 1) hCv rfl with h | ⟨h, j, hj⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, -j, by rw [hj, Int.cast_neg]⟩
      have hd1 : (PowerExtension.complexWithHeads E).powDefined a k := K.int_defined _ _ ha
      have hd2 : (PowerExtension.complexWithHeads E).powDefined c ((k + 1 : ℤ) : ℂ) := K.int_defined _ _ hc
      have hd3 := K.ne_zero _ _ hd2
      have hd4 := K.ne_zero _ _ hC1
      have hhead : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) n⁻¹ (-(k : ℂ)) (1 + n⁻¹) (z v) := by
        exact Or.inr ⟨add_comm _ _, hr', Or.inr ⟨k.toNat, by exact_mod_cast congrArg Neg.neg (Int.toNat_of_nonneg hk0).symm⟩⟩
      simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating,
        rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        K.pow_neg_one, H.dom, ea, eb, ec, ed, en, hp, eq, heZ, ha, hc, hn, hXv, hC0, hC1, hd1, hk2, hk3, hd4, hhead, complex_power_eq]
    · obtain ⟨hX0, hC0⟩ := near.self_of_nhds
      obtain ⟨dX, eX⟩ := cpow_euler_derivative hX0
      have main := hasDerivAt_binomial_pair_integral_hypergeometric2F1 (b := b) k ha hc hn hq hr' dX eX hC0 (Or.inr hk0)
      refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating,
          rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, ea, eb, ec, ed, en, hp, eq]
        change _ = (A t) ^ (k : ℂ) * C t ^ q
        rw [Complex.cpow_intCast]
      · apply Eventually.of_forall
        intro v
        simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating,
          rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers,
          K.pow_neg_one, H.head, ea, eb, ec, ed, en, hp, eq, heZ, add_comm (1 : ℂ) n⁻¹, complex_power_eq]
        rw [show (a * d - b * c) * v ^ n / (a * (c + d * v ^ n)) = z v by simp only [z, C, X]; ring]
        rw [hk1, Complex.cpow_intCast, Complex.cpow_neg]
        ring

private def binomialChartSample (p q : ℂ) (s : String) : ℂ :=
  if s = "p" then p else if s = "q" then q else if s = "a" then 1 else binomialCutSample s

private theorem binomial_chart_sample_near (E : HeadInterpretation ℂ) (p q : ℂ) :
    ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (binomialChartSample p q) "x" x)
      (undefinedOnBranchCutsOf rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.body [binomialPairCut]) := by
  have hA : ContinuousAt (fun x : ℂ => 1 + 2 * x ^ 2) 1 := by fun_prop
  have hC : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 := by fun_prop
  have hB : ContinuousAt (fun x : ℂ => (1 + 2 * x ^ 2) * (1 + x ^ 2)⁻¹) 1 :=
    hA.mul (hC.inv₀ (by norm_num))
  have h (f : ℂ → ℂ) (hf : ContinuousAt f 1) (h0 : f 1 ∈ Complex.slitPlane) :
      ∀ᶠ x in 𝓝 1, f x ∈ Complex.slitPlane := hf (Complex.isOpen_slitPlane.mem_nhds h0)
  filter_upwards [h _ continuousAt_id (by norm_num), h _ hA (by norm_num), h _ hC (by norm_num),
    h _ hB (by norm_num [Complex.slitPlane, Complex.div_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply])] with x hx hy hz hw
  change x ∈ Complex.slitPlane at hx
  change 1 + 2 * x ^ 2 ∈ Complex.slitPlane at hy
  change 1 + x ^ 2 ∈ Complex.slitPlane at hz
  change (1 + 2 * x ^ 2) * (1 + x ^ 2)⁻¹ ∈ Complex.slitPlane at hw
  have hz0 := Complex.slitPlane_ne_zero hz
  simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq]
  simp [ rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, binomialPairCut,
    DefinedWithPowers, evalWithPowers, binomialChartSample, binomialCutSample, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, Complex.cpow_neg_one, hx, hy, hz, hw, hz0]

/-- The sample `a = c = d = 1`, `b = n = 2`, `p = -1`, `q = -1/2`, `x = 1` is in the chart. -/
theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.body rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨binomialChartSample (-1) (-1/2), ?_, ?_⟩
  · norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm,
      binomialPairNonresonance, binomialChartSample, binomialCutSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_neg_one, intValue?_eq_some_iff]
  · exact binomial_chart_sample_near E (-1) (-1/2)

/-- The sample `a = c = d = 1`, `b = n = 2`, `p = 1/2`, `q = -2`, `x = 1` is in the chart. -/
theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.body rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨binomialChartSample (1/2) (-2), ?_, ?_⟩
  · norm_num [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm,
      binomialPairNonresonance, binomialChartSample, binomialCutSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_neg_one, intValue?_eq_some_iff]
  · exact binomial_chart_sample_near E (1/2) (-2)

/-- The sample `a = c = d = 1`, `b = n = 2`, `p = 1`, `q = -5/2`, `x = 1` is in the chart. -/
theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating.body := by
  refine ⟨binomialChartSample 1 (-5/2), ?_, ?_⟩
  · norm_num [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormTerminating, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm,
      binomialPairNonresonance, binomialChartSample, binomialCutSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_neg_one, intValue?_eq_some_iff]
  · exact (binomial_chart_sample_near E 1 (-5/2)).mono fun x hx =>
      ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).1

end OSR.Rubi
