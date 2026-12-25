import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Continuous normalized quotient Banach profiles are uniformly bounded

The actual historical normalized H and A profiles have the
form 1+a² times continuous-linear profile operators of the
Banach solution, and N is a continuous-linear projection.
A continuous parameter solution therefore bounds all three
profiles uniformly on the full compact interval, including
its endpoints. The subsequent raw-weight envelope does not
need separate pointwise estimates at each radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

abbrev QuotientWeightInterval:=Icc (0:ℝ) 1
abbrev QuotientWeightProfile:=C(QuotientWeightInterval,ℝ)

theorem actual_continuous_compact_profile_uniform_bound
    {P:Type*} [TopologicalSpace P] {b:P} {F:P→QuotientWeightProfile}
    (C:ContinuousAt F b):
    ∃K:ℝ,0≤K∧∀ᶠ s in 𝓝 b,∀u:QuotientWeightInterval,|F s u|≤K:=by
  let K:=‖F b‖+1
  have Kp:0<K:=by dsimp [K];positivity
  have G:=continuous_norm.continuousAt.tendsto.comp C.tendsto
  have near:∀ᶠ s in 𝓝 b,‖F s‖<K:=G.eventually (Iio_mem_nhds (by dsimp [K];linarith))
  refine ⟨K,Kp.le,?_⟩
  filter_upwards [near] with s hs
  intro u
  exact (by simpa only [Real.norm_eq_abs] using (F s).norm_coe_le_norm u : |F s u|≤‖F s‖).trans hs.le

def quotientNormalizedH {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (LH:E→L[ℝ]QuotientWeightProfile) (a:ℝ) (y:E):QuotientWeightProfile:=
  (1:QuotientWeightProfile)+(a^2) • LH y

def quotientNormalizedA {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (LH LA:E→L[ℝ]QuotientWeightProfile) (a:ℝ) (y:E):QuotientWeightProfile:=
  quotientNormalizedH LH a y+(a^2) • LA y

theorem actual_continuous_quotient_profile_factors_uniform
    {P E:Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b:P} {a:P→ℝ} {y:P→E}
    (A:ContinuousAt a b) (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile):
    ∃KH KA KN:ℝ,0≤KH∧0≤KA∧0≤KN∧
      ∀ᶠ s in 𝓝 b,∀u:QuotientWeightInterval,
        |quotientNormalizedH LH (a s) (y s) u|≤KH∧
        |quotientNormalizedA LH LA (a s) (y s) u|≤KA∧
        |LN (y s) u|≤KN:=by
  have HH:ContinuousAt (fun s=>quotientNormalizedH LH (a s) (y s)) b:=by
    unfold quotientNormalizedH
    exact continuousAt_const.add ((A.pow 2).smul (LH.continuous.continuousAt.comp Y))
  have AA:ContinuousAt (fun s=>quotientNormalizedA LH LA (a s) (y s)) b:=by
    unfold quotientNormalizedA
    exact HH.add ((A.pow 2).smul (LA.continuous.continuousAt.comp Y))
  have NN:ContinuousAt (fun s=>LN (y s)) b:=LN.continuous.continuousAt.comp Y
  obtain ⟨KH,KH0,H⟩:=actual_continuous_compact_profile_uniform_bound HH
  obtain ⟨KA,KA0,Q⟩:=actual_continuous_compact_profile_uniform_bound AA
  obtain ⟨KN,KN0,N⟩:=actual_continuous_compact_profile_uniform_bound NN
  refine ⟨KH,KA,KN,KH0,KA0,KN0,?_⟩
  filter_upwards [H,Q,N] with s h a n
  exact fun u=>⟨h u,a u,n u⟩

#print axioms actual_continuous_quotient_profile_factors_uniform
end AdS4CFT3.Scalar.Thermal.Homogeneous
