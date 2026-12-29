module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PolyLog
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.RewrittenFunctions

@[expose] public section
noncomputable section

/-! The dilogarithm reductions on neighborhoods where the written dilogarithm has a value. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section03_05

/-- The existing `Rewrites` predicate on zero multiples tests neighborhood domain inclusion. -/
def requiresDomain (F G : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F, .app2 .mul (.int 0) G]) .nil

private theorem defined_near_of_domain_condition {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ} {F G : Expr}
    (hR : ReadsRewrites (FieldInterpretation.complex.withHeadInterpretation E))
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (requiresDomain F G))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) G :=
  (hR _ _ hc.2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)).mono fun _ hv => hv.1.2

private theorem hasDerivAt_dilogarithm_of_one_sub {v : ℂ → ℂ} {v' t : ℂ}
    (hv : HasDerivAt v v' t) (hD : 1 + -v t ∈ Heads.polyLogPlane) (h1 : 1 + -v t ≠ 0) :
    HasDerivAt (fun x => Heads.complexPolyLog 2 (1 + -v x))
      (v' * (1 + -v t)⁻¹ * Complex.log (v t)) t := by
  have hd := (Heads.hasDerivAt_complexPolyLog 2 hD h1).comp t (hv.fun_neg.const_add 1)
  rw [show (2 : ℂ) - 1 = 1 by norm_num, Heads.complexPolyLog_one hD,
    show 1 - (1 + -v t) = v t by ring] at hd
  exact hd.congr_deriv (by rw [div_eq_mul_inv]; ring)

end Section03_05

open Section03_05

/-- `Li₂(1-v)` has a value on the written source, even when `v` is locally constant. -/
def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain : CalculusRule := { rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm with
  id := "integration.rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:33"
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.app1 .ln (.fn "v" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))))]) (.args [])] }

noncomputable def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads : List HeadSemantics := rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads ++ [Heads.rewrites]

theorem rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain_holds_complex :
    rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.HoldsForAllExponentsWithHeads rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads, Heads.polyLog,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hcs t hF => ?_⟩
  have Q := PowerDerivativeLaws.complexWithHeads E
  have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads]))
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads]) hE
  have hG := defined_near_of_domain_condition (reads_rewrites_complex (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain.heads]) hE)
    (hcs _ List.mem_cons_self) hF
  refine ⟨hG, ?_⟩
  simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, pl.head, pl.dom, Q.pow_neg_one, rd.val, rd.dom,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hG hF ⊢
  obtain ⟨⟨⟨_, _, dv⟩, _, hn⟩, _, _⟩ := hF
  have h1 := hn.self_of_nhds.elim id (Q.ne_zero _ _)
  have h := Section03_05.hasDerivAt_dilogarithm_of_one_sub dv.self_of_nhds.hasDerivAt hG.2.self_of_nhds h1
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simpa only [mul_assoc, hlog] using h.const_mul (env "q")

namespace Section03_05

/-- On the slit plane, the principal dilogarithm vanishes only at zero. Along a ray with nonzero
imaginary part its imaginary part is strictly monotone. On the real ray use its real part. -/
theorem dilogarithm_ne_zero {z : ℂ} (hz : z ∈ Heads.polyLogPlane) (hz0 : z ≠ 0) :
    Heads.complexPolyLog 2 z ≠ 0 := by
  let F := fun t : ℝ => Heads.complexPolyLog 2 ((t : ℂ) * z)
  have hchart (t : ℝ) (ht : t ∈ Set.Icc 0 1) : (t : ℂ) * z ∈ Heads.polyLogPlane := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h, Heads.polyLogPlane]
    rcases hz with hz | hz
    · exact Or.inl (by simpa [Complex.mul_im] using mul_ne_zero h.ne' hz)
    · refine Or.inr ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc
        t * z.re < t * 1 := mul_lt_mul_of_pos_left hz h
        _ ≤ 1 := by simpa using ht.2
  have hF : ContinuousOn F (Set.Icc 0 1) := fun t ht =>
    ((Heads.differentiableAt_complexPolyLog 2 (hchart t ht)).continuousAt.comp (f := fun r : ℝ => (r : ℂ) * z)
      ((Complex.continuous_ofReal.mul continuous_const).continuousAt)).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
      HasDerivAt F (-Complex.log (1 - (t : ℂ) * z) * (t : ℂ)⁻¹) t := by
    have h := (Heads.hasDerivAt_complexPolyLog 2 (hchart t ⟨ht.1.le, ht.2.le⟩)
      (mul_ne_zero (by exact_mod_cast ht.1.ne') hz0)).comp (t : ℂ) ((hasDerivAt_id _).mul_const z)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Heads.complexPolyLog_one (hchart t ⟨ht.1.le, ht.2.le⟩)] at h
    refine h.comp_ofReal.congr_deriv ?_
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp [hz0, show (t : ℂ) ≠ 0 by exact_mod_cast ht.1.ne']
  intro hzero
  have hzF : F 1 = F 0 := by simp [F, hzero, Heads.complexPolyLog_zero_right]
  have monotone_im {c : ℝ} (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < c * ((-Complex.log (1 - (t : ℂ) * z) * (t : ℂ)⁻¹).im)) : False := by
    have hm : StrictMonoOn (fun t => c * (F t).im) (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((Complex.continuous_im.comp_continuousOn hF).const_mul _) ?_
      intro t ht
      rw [interior_Icc] at ht
      have h := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hder t ht)).const_mul c).deriv
      change deriv (fun r => c * (F r).im) t = _ at h
      rw [h]
      exact hd t ht
    exact (ne_of_lt (hm (by norm_num) (by norm_num) zero_lt_one)) (congrArg (fun w : ℂ => c * w.im) hzF.symm)
  have monotone_re {c : ℝ} (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < c * ((-Complex.log (1 - (t : ℂ) * z) * (t : ℂ)⁻¹).re)) : False := by
    have hm : StrictMonoOn (fun t => c * (F t).re) (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((Complex.continuous_re.comp_continuousOn hF).const_mul _) ?_
      intro t ht
      rw [interior_Icc] at ht
      have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hder t ht)).const_mul c).deriv
      change deriv (fun r => c * (F r).re) t = _ at h
      rw [h]
      exact hd t ht
    exact (ne_of_lt (hm (by norm_num) (by norm_num) zero_lt_one)) (congrArg (fun w : ℂ => c * w.re) hzF.symm)
  rcases lt_trichotomy 0 z.im with hp | hr | hn
  · apply monotone_im (c := 1)
    intro t ht
    simp only [one_mul, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, Complex.neg_re,
      mul_zero, Complex.ofReal_re, Complex.neg_im, zero_add, Complex.log_im]
    apply mul_pos (neg_pos.mpr (Complex.arg_neg_iff.mpr ?_)) (inv_pos.mpr ht.1)
    simpa [Complex.sub_im, Complex.mul_im] using neg_lt_zero.mpr (mul_pos ht.1 hp)
  · have hre : z.re < 1 := hz.resolve_left (fun h => h hr.symm)
    have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hr)
    have hzre : z.re ≠ 0 := fun h => hz0 (by rw [← hzreal, h, Complex.ofReal_zero])
    apply monotone_re (c := z.re)
    intro t ht
    have h1 : 0 < 1 - t * z.re := by linarith [mul_lt_mul_of_pos_left hre ht.1, ht.2]
    have hreal : 1 - (t : ℂ) * z = ((1 - t * z.re : ℝ) : ℂ) := by
      conv_lhs => rw [← hzreal, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [hreal]
    simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_im, Complex.neg_im,
      mul_zero, Complex.ofReal_re, Complex.neg_re, sub_zero, Complex.log_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
    rcases lt_or_gt_of_ne hzre with hn | hp
    · exact mul_pos_of_neg_of_neg hn (mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.log_pos (by nlinarith [mul_neg_of_pos_of_neg ht.1 hn]))) (inv_pos.mpr ht.1))
    · exact mul_pos hp (mul_pos
        (neg_pos.mpr (Real.log_neg h1 (by nlinarith [mul_pos ht.1 hp]))) (inv_pos.mpr ht.1))
  · apply monotone_im (c := -1)
    intro t ht
    have him : 0 < (1 - (t : ℂ) * z).im := by
      simpa [Complex.sub_im, Complex.mul_im] using neg_pos.mpr (mul_neg_of_pos_of_neg ht.1 hn)
    have ha : 0 < (1 - (t : ℂ) * z).arg := lt_of_le_of_ne
      (Complex.arg_nonneg_iff.mpr him.le) (fun he => him.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
    simpa [← Complex.ofReal_inv, Complex.mul_im, Complex.log_im] using mul_pos ha (inv_pos.mpr ht.1)

/-- With the written divisor and dilogarithm defined, differentiability of the primitive forces
    differentiability of its weighted logarithm factor. -/
theorem differentiableAt_factor_of_dilogarithm_product {w v r : ℂ → ℂ} {t : ℂ}
    (hv : DifferentiableAt ℂ v t) (hr : DifferentiableAt ℂ r t)
    (hchart : 1 + -v t ∈ Heads.polyLogPlane) (h1 : 1 + -v t ≠ 0)
    (h : DifferentiableAt ℂ (fun x => w x * Heads.complexPolyLog 2 (1 + -v x) - r x) t) :
    DifferentiableAt ℂ w t := by
  have hD := (hasDerivAt_dilogarithm_of_one_sub hv.hasDerivAt hchart h1).differentiableAt
  have hd := (h.add hr).div hD (dilogarithm_ne_zero hchart h1)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hD.continuousAt.eventually_ne (dilogarithm_ne_zero hchart h1)] with x hx
  symm
  dsimp at hx ⊢
  rw [sub_add_cancel, mul_div_cancel_right₀ _ hx]

/-- Differentiate `a+b log(u)` using `exp(log u)=u`, even when the inner value lies on the cut. -/
private theorem hasDerivAt_affine_log_of_differentiable {u : ℂ → ℂ} {t a b : ℂ} (h0 : u t ≠ 0)
    (du : HasDerivAt u (deriv u t) t)
    (h : DifferentiableAt ℂ (fun x => a + b * Complex.log (u x)) t) :
    HasDerivAt (fun x => a + b * Complex.log (u x)) (b * (deriv u t * (u t)⁻¹)) t := by
  by_cases hb : b = 0
  · simpa [hb] using hasDerivAt_const t a
  have logdiff : DifferentiableAt ℂ (fun x => Complex.log (u x)) t := by
    refine (((h.sub_const a).const_mul b⁻¹).congr_of_eventuallyEq (.of_forall fun x => ?_))
    dsimp
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have eu := logdiff.hasDerivAt.cexp
  have he : (fun x => Complex.exp (Complex.log (u x))) =ᶠ[𝓝 t] u :=
    (du.continuousAt.eventually_ne h0).mono fun _ hx => Complex.exp_log hx
  have key := (eu.congr_of_eventuallyEq he.symm).unique du
  rw [Complex.exp_log h0, mul_comm] at key
  have eq : deriv (fun x => Complex.log (u x)) t = deriv u t * (u t)⁻¹ := by
    rw [← key, mul_assoc, mul_inv_cancel₀ h0, mul_one]
  rw [← eq]
  exact (logdiff.hasDerivAt.const_mul b).const_add a

end Section03_05

/-- Preserve the result and residual; only their written domains and the composed derivative are needed. -/
def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart : CalculusRule := { rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction with
  id := "integration.rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:34"
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")]))))) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))))), (.app2 .mul (.int 0) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "q") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")]))))))]) (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]) (.args [])] }

noncomputable def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads : List HeadSemantics :=
  [Heads.polyLog, Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.HoldsForAllExponentsWithHeads rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads, Heads.polyLog, Heads.derivative,
    Heads.rewrites, Heads.rewritesSymbol], fun E hE env hcs t hF => ?_⟩
  have Q := PowerDerivativeLaws.complexWithHeads E
  have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads]))
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads]) hE
  have hG := defined_near_of_domain_condition (reads_rewrites_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart.heads]) hE)
    (hcs _ List.mem_cons_self) hF
  constructor
  · intro i hi
    have hi' : i = rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.integrals.head! := by
      simpa [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction] using hi
    exact hi' ▸ hG.mono fun _ h => h.2
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, pl.head, pl.dom,
    assignmentWithIntegralValues, Q.pow_neg_one, rd.val, rd.dom, hlog, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere,
    DefinedSomewhereWithPowers] at hG hF ⊢
  obtain ⟨⟨hu, _⟩, ⟨_, _, hv⟩, _, h1⟩ := hF
  obtain ⟨⟨_, _, dL⟩, ⟨pchart, _, _, du⟩, _, _⟩ := hG
  have hp := Section03_05.hasDerivAt_dilogarithm_of_one_sub hv.self_of_nhds.hasDerivAt
    pchart.2.self_of_nhds (h1.self_of_nhds.elim id (Q.ne_zero _ _))
  have hLn : ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined z → z ≠ 0 := by
    intro z h
    exact h
  have hl := Section03_05.hasDerivAt_affine_log_of_differentiable (a := env "q" * env "a")
    (b := env "q" * env "b") (hLn _ hu.2.self_of_nhds) du.self_of_nhds.hasDerivAt
    (by simpa only [mul_add, mul_assoc] using dL.self_of_nhds)
  intro Φ hΦ
  refine ⟨⟨hu, pchart⟩, ?_⟩
  refine ((hl.fun_mul hp).fun_add (hΦ.const_mul (env "b")).fun_neg).congr_of_eventuallyEq
    (.of_forall fun x => by simp only [mul_add, mul_assoc]) |>.congr_deriv ?_
  ring

private noncomputable def dilogarithmCharts : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyLog"⟩, Heads.polyLog.complex.get (by rfl)),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning), (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun name _ => if name = "u" then -1 else 1 / 2, fnDefined := fun _ _ => True }

/-- Both rules admit stationary `v=1/2`; the second also admits stationary `u=-1` on the log cut. -/
example :
    let E := dilogarithmCharts
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∀ r ∈ [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart],
      AllConditionsHold I P (fun _ => 1) r.conditions ∧ TermIsDefined I P (fun _ => 1) r.body := by
  intro E I P r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hpos : ((1 : ℂ) / 2).re < 1 := by norm_num [Complex.div_re]
  rcases hr with rfl | rfl <;> norm_num [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormOnWrittenDilogarithmDomain, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionOnComposedLogarithmChart, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, requiresDomain,
    E, I, P, dilogarithmCharts,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    HeadInterpretation.ofList, lookupMeaning, Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.derivativeMeaning,
    Heads.polyLog, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, Heads.polyLogPlane,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.sub_re, Complex.mul_re, Complex.div_re] at *

end OSR.Rubi
