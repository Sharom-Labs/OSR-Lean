module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # The dilogarithm of a function, by parts

`d/dx PolyLog[2,u] = -Log[1-u]*u'/u`, so that integration by parts leaves an elementary
logarithm.  The written quotient `Log[1-u]/u` has no value at a zero of `u`, but the
gap is removable: `logOneSubOver` has the limit `-1` there and is the quotient everywhere else.
With it the rules hold at each point at which `u` is differentiable and has a value off the cut
`[1, ∞)`.  Nothing else is asked of `u`; that it is rational is only a choice of the rules.

The rules were proposed by Ben Ruijl, https://github.com/RuleBasedIntegration/Rubi/issues/63. -/

namespace OSR.RubiExtension.Dilogarithm

open Filter Topology Heads

open Classical in
/-- `Log[1-w]/w`, with its limit at the removable gap `w = 0`. -/
noncomputable def logOneSubOver {K : Type} [Field K] (ell : K → K) (w : K) : K :=
  if w = 0 then -1 else ell (1-w)/w

/-- `Int[PolyLog[2,u],x] = x*PolyLog[2,u] + Int[x*D[u,x]*Log[1-u]/u,x]` at each point `x` at which
`u` is differentiable and has a value in `D`. -/
def ByPartsStatement {K : Type} [NontriviallyNormedField K] (Li ell : K → K) (D : Set K) : Prop :=
  ∀ (u J : K → K) (x : K), DifferentiableAt K u x → u x ∈ D →
    HasDerivAt J (x * deriv u x * logOneSubOver ell (u x)) x →
    HasDerivAt (fun t => t * Li (u t) + J t) (Li (u x)) x

/-- The same with the weight `(d+e*x)^m` for an integer `m ≠ -1`.  A negative power needs `d+e*x ≠ 0`. -/
def WeightedByPartsStatement {K : Type} [NontriviallyNormedField K] (Li ell : K → K) (D : Set K) : Prop :=
  ∀ (u J : K → K) (d e x : K) (m : ℤ), e ≠ 0 → m ≠ -1 → (0 ≤ m ∨ d+e*x ≠ 0) →
    DifferentiableAt K u x → u x ∈ D →
    HasDerivAt J ((d+e*x)^(m+1) * deriv u x * logOneSubOver ell (u x)) x →
    HasDerivAt (fun t => (d+e*t)^(m+1)/(e*((m : K)+1)) * Li (u t) + 1/(e*((m : K)+1)) * J t)
      ((d+e*x)^m * Li (u x)) x

/-- The dilogarithm has the derivative `-Log[1-w]/w` on the whole cut plane, zero included. -/
theorem hasDerivAt_dilog_complex {w : ℂ} (hw : w ∈ polyLogPlane) :
    HasDerivAt (complexPolyLog 2) (-logOneSubOver Complex.log w) w := by
  have off {z : ℂ} (hz : z ∈ polyLogPlane) (h0 : z ≠ 0) :
      HasDerivAt (complexPolyLog 2) (-logOneSubOver Complex.log z) z := by
    have h := hasDerivAt_complexPolyLog 2 hz h0
    rw [show (2 : ℂ)-1 = 1 by norm_num, complexPolyLog_one hz] at h
    simpa only [logOneSubOver, ite_eq_right h0, neg_div] using h
  rcases eq_or_ne w 0 with rfl | h0
  · have hopen : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ polyLogPlane := by
      filter_upwards [(Complex.continuous_re.tendsto 0).eventually (gt_mem_nhds one_pos)] with z hz
      exact .inr hz
    have hd : DifferentiableOn ℂ (complexPolyLog 2) {z | z ∈ polyLogPlane} := fun z hz =>
      (differentiableAt_complexPolyLog 2 hz).differentiableWithinAt
    have hc : ContinuousAt (deriv (complexPolyLog 2)) 0 := (hd.analyticAt hopen).deriv.continuousAt
    have hl : HasDerivAt (fun z : ℂ => Complex.log (1-z)) (-1) 0 := by
      have h := (Complex.hasDerivAt_log (show (1 : ℂ)-0 ∈ Complex.slitPlane by simp)).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_sub 1)
      simpa [Function.comp_def] using h
    have ht := hl.tendsto_slope_zero.neg
    have he : (fun z : ℂ => -(z⁻¹ • (Complex.log (1-(0+z)) - Complex.log (1-0)))) =ᶠ[𝓝[≠] 0]
        deriv (complexPolyLog 2) := by
      filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
      have hz0 : z ≠ 0 := hz0
      rw [(off hz hz0).deriv, logOneSubOver, ite_eq_right hz0]
      simp [div_eq_inv_mul]
    have hlim := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' he)
    have h := (differentiableAt_complexPolyLog 2 hw).hasDerivAt
    rw [hlim] at h
    simpa [logOneSubOver] using h
  · exact off hw h0

theorem hasDerivAt_dilog_real {w : ℝ} (hw : w < 1) :
    HasDerivAt (realPolyLog 2) (-logOneSubOver Real.log w) w := by
  have h := (hasDerivAt_dilog_complex (ofReal_mem_polyLogPlane.2 hw)).real_of_complex
  have hf : (fun x : ℝ => (complexPolyLog 2 (x : ℂ)).re) = realPolyLog 2 := by
    funext x; simp [realPolyLog]
  rw [hf] at h
  refine h.congr_deriv ?_
  rcases eq_or_ne w 0 with rfl | h0
  · simp [logOneSubOver]
  · rw [logOneSubOver, logOneSubOver, ite_eq_right h0, ite_eq_right (Complex.ofReal_ne_zero.2 h0),
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith), ← Complex.ofReal_div,
      ← Complex.ofReal_neg, Complex.ofReal_re]

section Generic
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {Li ell : K → K} {D : Set K}

private theorem weighted_by_parts (hLi : ∀ w ∈ D, HasDerivAt Li (-logOneSubOver ell w) w) :
    WeightedByPartsStatement Li ell D := by
  intro u J d e x m he hm hx hu hD hJ
  have hm' : (m : K)+1 ≠ 0 := by
    intro h
    exact hm (by exact_mod_cast (eq_neg_of_add_eq_zero_left h : (m : K) = -1))
  have da : HasDerivAt (fun t => d+e*t) e x := by
    simpa using ((hasDerivAt_id x).const_mul e).const_add d
  have dp : HasDerivAt (fun t => (d+e*t)^(m+1)) (((m : K)+1)*(d+e*x)^m*e) x := by
    have h := (hasDerivAt_zpow (m+1) (d+e*x) (hx.symm.imp_right fun h => by omega)).comp x da
    simpa [Function.comp_def] using h
  have dL := (hLi _ hD).comp x hu.hasDerivAt
  refine (((dp.div_const (e*((m : K)+1))).mul dL).add (hJ.const_mul (1/(e*((m : K)+1))))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

omit [CharZero K] in
private theorem by_parts (hLi : ∀ w ∈ D, HasDerivAt Li (-logOneSubOver ell w) w) :
    ByPartsStatement Li ell D := by
  intro u J x hu hD hJ
  refine (((hasDerivAt_id x).mul ((hLi _ hD).comp x hu.hasDerivAt)).add hJ).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  ring

end Generic

theorem dilogarithm_by_parts_holds_real : ByPartsStatement (realPolyLog 2) Real.log {w | w < 1} :=
  by_parts fun _ hw => hasDerivAt_dilog_real hw

theorem dilogarithm_by_parts_holds_complex :
    ByPartsStatement (complexPolyLog 2) Complex.log polyLogPlane :=
  by_parts fun _ hw => hasDerivAt_dilog_complex hw

theorem weighted_dilogarithm_by_parts_holds_real :
    WeightedByPartsStatement (realPolyLog 2) Real.log {w | w < 1} :=
  weighted_by_parts fun _ hw => hasDerivAt_dilog_real hw

theorem weighted_dilogarithm_by_parts_holds_complex :
    WeightedByPartsStatement (complexPolyLog 2) Complex.log polyLogPlane :=
  weighted_by_parts fun _ hw => hasDerivAt_dilog_complex hw

end OSR.RubiExtension.Dilogarithm
