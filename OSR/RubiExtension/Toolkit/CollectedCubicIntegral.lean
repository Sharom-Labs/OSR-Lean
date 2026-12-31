module

public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral
public import OSR.RubiExtension.Toolkit.RealSplitCubicIntegral
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.ComplexCubicChartSelection
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.RubiExtension.Toolkit.SquareNormalization

@[expose] public section

/-! # Split cubic terminals with coincident rational factors

A coincidence in the rational coefficient does not make the cubic singular.
Collect the signed orders before invoking the distinct-pole theorem.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial Filter
open scoped Topology Classical BigOperators

/-- Distinct branch roots suffice on the real cubic; the rational factors
can meet each other or meet a branch root. -/
theorem real_collected_cubic_primitive {ι : Type*} (S : Finset ι)
    (σ : Fin 3 → ℝ) (ρ : ι → ℝ) (hσ : Function.Injective σ)
    {q x : ℝ} {Y : ℝ → ℝ} (hY : Y x ≠ 0) (hy : DifferentiableAt ℝ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*∏ i, (t-σ i))
    (e : ι → ℤ) (k : ℝ) (hreg : ∀ i ∈ S, e i < 0 → x ≠ ρ i) :
    let E (v : ℝ) := ∑ i ∈ S with ρ i = v, e i
    ∃ a b c : ℝ, a < b ∧ b < c ∧ (∀ t, (∏ i, (t-σ i)) = (t-a)*(t-b)*(t-c)) ∧
      let poles := (S.image ρ).filter fun v => E v < 0 ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c
      ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ℝ → ℝ), RationalGerm x D ∧
        HasDerivAt (fun t => D t*Y t + realSplitCubicPrimitive poles id C a b c q x (Y x) A B t)
          (k*(∏ i ∈ S, (x-ρ i)^e i)/Y x) x := by
  intro E
  let T := S.image ρ
  let N := C k * ∏ v ∈ T, (X-C v)^(E v).toNat
  let P := T.filter fun v => E v < 0
  obtain ⟨hP,hN⟩ := split_collected_zpow_polynomial S ρ e k x hreg
  obtain ⟨a,b,c,hab,hbc,hsort⟩ := sorted_three_factors σ hσ
  have hSq' : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)) :=
    hSq.mono fun t ht => by simpa only [hsort] using ht
  have hQ : HasDerivAt (fun t => q*((t-a)*(t-b)*(t-c)))
      (q*((x-b)*(x-c)+(x-a)*(x-c)+(x-a)*(x-b))) x := by
    refine (((((hasDerivAt_id x).sub_const a).fun_mul ((hasDerivAt_id x).sub_const b)).fun_mul
      ((hasDerivAt_id x).sub_const c)).const_mul q).congr_deriv ?_
    simp only [id_eq]
    ring
  obtain ⟨D,A,B,C,hD,hF⟩ := real_split_cubic_hermite_primitive (s := P) (ρ := id) hab hbc hY
    hSq'.self_of_nhds (hasDerivAt_of_sheet_square hy.hasDerivAt hQ hY hSq')
    (fun _ _ _ _ h => h) hP (fun v => (-(E v)).toNat) N
  change (N.eval x / ∏ v ∈ P, (x-v)^(-(E v)).toNat) = _ at hN
  simp only [id_eq,hN] at hF
  refine ⟨a,b,c,hab,hbc,hsort,D,A,B,C,hD,?_⟩
  simpa only [P,T,Finset.filter_filter,id_eq] using hF

/-- The complex result uses the prescribed chart only. A cut test is
required only for a retained pole away from the three branch roots. -/
theorem complex_collected_cubic_primitive {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (e : ι → ℤ) (g : ℂ) (hreg : ∀ i ∈ S, e i < 0 → x ≠ ρ i) :
    let E (v : ℂ) := ∑ i ∈ S with ρ i = v, e i
    let P := (S.image ρ).filter fun v => E v < 0
    let U := cubicLegendreCoordinate a b
    let u := U x
    let k := (b-a)/(c-a)
    u ≠ 0 → 1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (∀ v ∈ P, U v*(1-U v)*(1-k*U v) ≠ 0 → 1-(U v)⁻¹*u ∈ Complex.slitPlane) →
    ∃ (B : ℂ → ℂ) (A C : ℂ) (r : ℂ → ℂ), RationalGerm u B ∧
      HasDerivAt (complexSplitCubicPrimitive P id r a b c q x Y B A C)
        (g*(∏ i ∈ S, (x-ρ i)^e i)/Y x) x := by
  intro E P U u k hu h₁ hk hp
  let N := C g * ∏ v ∈ S.image ρ, (X-C v)^(E v).toNat
  obtain ⟨hP,hN⟩ := split_collected_zpow_polynomial S ρ e g x hreg
  obtain ⟨B,A,C,r,hB,hF⟩ := complex_split_cubic_hermite_primitive (s := P) (ρ := id)
    hab hac hbc hq hy hSq (fun _ _ _ _ h => h) hP (fun v => (-(E v)).toNat) N hu h₁ hk hp
  change (N.eval x / ∏ v ∈ P, (x-v)^(-(E v)).toNat) = _ at hN
  refine ⟨B,A,C,r,hB,?_⟩
  simpa only [id_eq,hN] using hF

/-- The affine chart can be selected after collecting the orders. The
compatibility test concerns only retained nonbranch poles. -/
theorem complex_collected_cubic_joint_affine_primitive {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {a b c q x : ℂ} {Y : ℂ → ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q ≠ 0) (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)))
    (e : ι → ℤ) (g : ℂ) (hreg : ∀ i ∈ S, e i < 0 → x ≠ ρ i) :
    let E (v : ℂ) := ∑ i ∈ S with ρ i = v, e i
    let P := (S.image ρ).filter fun v => E v < 0
    (∃ A ∈ ({a,b,c} : Set ℂ), ∀ v ∈ P, v ≠ a → v ≠ b → v ≠ c →
      (v-A)/(v-x) ∈ Complex.slitPlane) →
    ∃ A B C : ℂ, (∀ t, (t-a)*(t-b)*(t-c) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ) (R : ℂ → ℂ), RationalGerm (cubicLegendreCoordinate A B x) D ∧
        HasDerivAt (complexSplitCubicPrimitive P id R A B C q x Y D F E)
          (g*(∏ i ∈ S, (x-ρ i)^e i)/Y x) x := by
  intro E P hcut
  let N := C g * ∏ v ∈ S.image ρ, (X-C v)^(E v).toNat
  obtain ⟨hP,hN⟩ := split_collected_zpow_polynomial S ρ e g x hreg
  obtain ⟨A,B,C,he,D,F,E',R,hD,hF⟩ := complex_split_cubic_joint_affine_primitive (s := P) (ρ := id)
    hab hac hbc hq hY hy hSq (fun _ _ _ _ h => h) hP (fun v => (-(E v)).toNat) N hcut
  change (N.eval x / ∏ v ∈ P, (x-v)^(-(E v)).toNat) = _ at hN
  refine ⟨A,B,C,he,D,F,E',R,hD,?_⟩
  simpa only [id_eq,hN] using hF

end OSR.RubiExtension.Toolkit
