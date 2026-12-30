module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Primitives on a neighborhood, including a local logarithm -/

namespace OSR.RubiExtension

open Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- One primitive works on a neighborhood of the indicated point. -/
def LocalPrimitive (f : K → K) (x : K) : Prop :=
  ∃ F : K → K, ∀ᶠ y in 𝓝 x, HasDerivAt F (f y) y

theorem LocalPrimitive.congr {f g : K → K} {x : K} (hf : LocalPrimitive f x)
    (he : f =ᶠ[𝓝 x] g) : LocalPrimitive g x := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨F, (hF.and he).mono fun _ ⟨h, e⟩ => e ▸ h⟩

theorem LocalPrimitive.const_mul {f : K → K} {x : K} (hf : LocalPrimitive f x) (c : K) :
    LocalPrimitive (fun y => c * f y) x := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun y => c * F y, hF.mono fun _ h => h.const_mul c⟩

theorem LocalPrimitive.add {f g : K → K} {x : K} (hf : LocalPrimitive f x) (hg : LocalPrimitive g x) :
    LocalPrimitive (fun y => f y + g y) x := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun y => F y + G y, (hF.and hG).mono fun _ ⟨h, h'⟩ => h.add h'⟩

theorem LocalPrimitive.sub {f g : K → K} {x : K} (hf : LocalPrimitive f x) (hg : LocalPrimitive g x) :
    LocalPrimitive (fun y => f y - g y) x := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun y => F y - G y, (hF.and hG).mono fun _ ⟨h, h'⟩ => h.sub h'⟩

theorem LocalPrimitive.sum {ι : Type} (s : Finset ι) (f : ι → K → K) (x : K)
    (h : ∀ i ∈ s, LocalPrimitive (f i) x) : LocalPrimitive (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, Eventually.of_forall fun y => by simpa using hasDerivAt_const y (0 : K)⟩
  | @insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self i s)
    have hb := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (ha.add hb).congr (Eventually.of_forall fun y => (Finset.sum_insert (f := fun i => f i y) hi).symm)

/-- The only field-specific logarithm law needed by the terminal rules.
The complex witness uses `log (f(y)/f(x))`, so even a negative value at `x`
is allowed. -/
def HasLocalLog (K : Type) [NontriviallyNormedField K] : Prop :=
  ∀ (f f' : K → K) (x : K), f x ≠ 0 → (∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) →
    LocalPrimitive (fun y => f' y / f y) x

theorem hasLocalLog_real : HasLocalLog ℝ := by
  intro f f' x hx h
  have hne := h.self_of_nhds.continuousAt.eventually_ne hx
  exact ⟨fun y => Real.log (f y), (h.and hne).mono fun _ ⟨hy, hn⟩ => by simpa [div_eq_mul_inv, mul_comm] using hy.log hn⟩

theorem hasLocalLog_complex : HasLocalLog ℂ := by
  intro f f' x hx h
  have h0 : f x / f x ∈ Complex.slitPlane := by simp [hx]
  have hd := h.self_of_nhds.div_const (f x)
  have hcut := (Complex.isOpen_slitPlane.mem_nhds h0)
  have hvalid := hd.continuousAt.eventually hcut
  refine ⟨fun y => Complex.log (f y / f x), (h.and hvalid).mono fun y ⟨hy, hc⟩ => ?_⟩
  have hne : f y ≠ 0 := fun hz => Complex.slitPlane_ne_zero hc (by simp [hz])
  convert (hy.div_const (f x)).clog hc using 1
  field_simp

end OSR.RubiExtension
