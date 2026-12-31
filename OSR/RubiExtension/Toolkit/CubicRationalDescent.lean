module

public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Rational even and odd parts at a branch of a quadratic cover -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial

variable {K : Type} [NontriviallyNormedField K] {a : K}

private theorem cubic_pair_mul {Q f g h j : K → K}
    (hQ : RationalGerm a Q) (hf : RationalGerm a f) (hg : RationalGerm a g)
    (hh : RationalGerm a h) (hj : RationalGerm a j) :
    ∃ e o : K → K, RationalGerm a e ∧ RationalGerm a o ∧
      ∀ t z, z^2 = Q t → (f t+z*g t)*(h t+z*j t) = e t+z*o t := by
  refine ⟨fun t => f t*h t+Q t*g t*j t,fun t => f t*j t+g t*h t,
    (hf.mul hh).add ((hQ.mul hg).mul hj),(hf.mul hj).add (hg.mul hh),?_⟩
  intro t z hz
  linear_combination g t*j t*hz

private theorem cubic_pair_pow {Q f g : K → K}
    (hQ : RationalGerm a Q) (hf : RationalGerm a f) (hg : RationalGerm a g) (n : ℕ) :
    ∃ e o : K → K, RationalGerm a e ∧ RationalGerm a o ∧
      ∀ t z, z^2 = Q t → (f t+z*g t)^n = e t+z*o t := by
  induction n with
  | zero => exact ⟨fun _ => 1,fun _ => 0,RationalGerm.constant 1,RationalGerm.constant 0,by simp⟩
  | succ n ih =>
    obtain ⟨e,o,he,ho,hpow⟩ := ih
    obtain ⟨l,r,hl,hr,hmul⟩ := cubic_pair_mul hQ he ho hf hg
    exact ⟨l,r,hl,hr,fun t z hz => by rw [pow_succ,hpow t z hz,hmul t z hz]⟩

private theorem cubic_pair_eval {Q f g : K → K}
    (hQ : RationalGerm a Q) (hf : RationalGerm a f) (hg : RationalGerm a g) (P : Polynomial K) :
    ∃ e o : K → K, RationalGerm a e ∧ RationalGerm a o ∧
      ∀ t z, z^2 = Q t → P.eval (f t+z*g t) = e t+z*o t := by
  induction P using Polynomial.induction_on' with
  | add P R ihP ihR =>
    obtain ⟨p,q,hp,hq,hP⟩ := ihP
    obtain ⟨r,s,hr,hs,hR⟩ := ihR
    refine ⟨fun t => p t+r t,fun t => q t+s t,hp.add hr,hq.add hs,fun t z hz => ?_⟩
    rw [eval_add,hP t z hz,hR t z hz]
    ring
  | monomial n c =>
    obtain ⟨e,o,he,ho,hpow⟩ := cubic_pair_pow hQ hf hg n
    refine ⟨fun t => c*e t,fun t => c*o t,he.const_mul c,ho.const_mul c,fun t z hz => ?_⟩
    rw [eval_monomial,hpow t z hz]
    ring

/-- A rational coefficient on the quadratic cover splits into even and
odd rational germs at a branch. The conjugate denominator has the same
nonzero value at the branch, so taking the norm does not introduce a
pole there. The resulting identity is uniform over both sheets. -/
theorem rational_descend_at_branch {Q f g : K → K}
    (hQ : RationalGerm a Q) (hf : RationalGerm a f) (hg : RationalGerm a g) (ha : Q a = 0)
    (N D : Polynomial K) (hD : D.eval (f a) ≠ 0) :
    ∃ e o : K → K, RationalGerm a e ∧ RationalGerm a o ∧
      ∀ᶠ t in 𝓝 a, ∀ z, z^2 = Q t → N.eval (f t+z*g t)/D.eval (f t+z*g t) = e t+z*o t := by
  obtain ⟨n,l,hn,hl,hNe⟩ := cubic_pair_eval hQ hf hg N
  obtain ⟨d,j,hd,hj,hDe⟩ := cubic_pair_eval hQ hf hg D
  let M (t : K) := d t^2-Q t*j t^2
  have hM : RationalGerm a M := by
    simpa only [M,pow_two] using (hd.mul hd).sub (hQ.mul (hj.mul hj))
  have hda : d a ≠ 0 := by
    have he₀ : D.eval (f a) = d a := by simpa using hDe a 0 (by simp [ha])
    rwa [← he₀]
  have hMa : M a ≠ 0 := by simpa [M,ha] using pow_ne_zero 2 hda
  let e (t : K) := (n t*d t-Q t*l t*j t)/M t
  let o (t : K) := (l t*d t-n t*j t)/M t
  have he : RationalGerm a e := ((hn.mul hd).sub ((hQ.mul hl).mul hj)).div hM hMa
  have ho : RationalGerm a o := ((hl.mul hd).sub (hn.mul hj)).div hM hMa
  obtain ⟨P,R,hR,hEq⟩ := hM
  have hp : P.eval a ≠ 0 := fun h => hMa (by rw [hEq.self_of_nhds,h,zero_div])
  refine ⟨e,o,he,ho,?_⟩
  filter_upwards [hEq,(Polynomial.continuousAt P).eventually_ne hp,
    (Polynomial.continuousAt R).eventually_ne hR] with t ht hpt hrt
  have hMt : M t ≠ 0 := by rw [ht]; exact div_ne_zero hpt hrt
  intro z hz
  have hm : (d t+z*j t)*(d t-z*j t) = M t := by
    dsimp [M]
    linear_combination -(j t)^2*hz
  have hdt : d t+z*j t ≠ 0 := left_ne_zero_of_mul (hm ▸ hMt)
  rw [hNe t z hz,hDe t z hz]
  apply (div_eq_iff hdt).mpr
  change n t+z*l t = ((n t*d t-Q t*l t*j t)/M t+z*((l t*d t-n t*j t)/M t))*(d t+z*j t)
  field_simp [hMt]
  dsimp [M]
  linear_combination (-(l t*d t-n t*j t)*j t)*hz

end OSR.RubiExtension.Toolkit
