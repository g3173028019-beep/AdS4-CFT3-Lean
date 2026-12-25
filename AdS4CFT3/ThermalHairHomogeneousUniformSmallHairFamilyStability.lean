import AdS4CFT3.ThermalHairHomogeneousOriginalCompleteSmallHairStability

/-! # A single quantitative weighted small-hair envelope implies homogeneous stability

If the original mass/r, scalar amplitude, weighted gradient r²φ′
and weighted force r V′ are controlled by one nonnegative δ,
the quartic potential (h≥0) is bounded below by −(9/8)δ² and is
nonpositive for hδ²≤9/2. The exact original deformed-potential
margin criterion reduces to the explicit polynomial

    (9/2)δ+10 γ δ²+(9/2)γ²δ⁴ ≤ 3/4.

With nonnegative physical fixed-entropy curvature, the actual
finite-hair homogeneous Robin growth spectrum is then empty.
A genuine weighted-continuous family approaching the bald
R=1 saddle satisfies this geometric smallness criterion
throughout a sufficiently small parameter neighborhood.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousSmallHairMargin (γ δ:ℝ):ℝ:=(9/2)*δ+10*γ*δ^2+(9/2)*γ^2*δ^4

theorem homogeneous_small_hair_margin_polynomial (γ δ:ℝ):
    (9/2)*δ+2*γ*(δ^2*(3+2*γ*((9/8)*δ^2)))+4*γ*(δ*δ)=homogeneousSmallHairMargin γ δ:=by
  unfold homogeneousSmallHairMargin
  ring

theorem quartic_potential_lower_from_small_amplitude {h x δ:ℝ} (hp:0≤h) (δp:0≤δ) (small:|x|≤δ):
    -((9/8)*δ^2)≤qBFPotential h x:=by
  have s:x^2≤δ^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) δp).mpr small
  have ps:0≤(h/4)*x^4:=by positivity
  unfold qBFPotential
  linarith

theorem quartic_amplitude_condition_from_small_amplitude {h x δ:ℝ} (hp:0≤h) (δp:0≤δ)
    (small:|x|≤δ) (amp:h*δ^2≤9/2):
    h*x^2≤9/2:=by
  have sq:x^2≤δ^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) δp).mpr small
  exact (mul_le_mul_of_nonneg_left sq hp).trans amp

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)

theorem actual_original_uniform_small_hair_homogeneous_Robin_stability
    (hp:0≤h) {δ:ℝ} (δp:0≤δ) (margin:homogeneousSmallHairMargin γ δ≤3/4) (amp:h*δ^2≤9/2)
    (mass:∀r>R,|m (t,r)/r|≤δ)
    (scalar:∀r>R,|φ (t,r)|≤δ)
    (gradient:∀r>R,|r^2*deriv (qBFFamilySlice φ t) r|≤δ)
    (force:∀r>R,|r*qBFQuarticForce h (φ (t,r))|≤δ)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (curvature:0≤(C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode (legacyQuarticProblem R γ lam μ t h m χ φ) C.τ κ z:=by
  have mm:(9/2)*δ+2*γ*(δ^2*(3+2*γ*((9/8)*δ^2)))+4*γ*(δ*δ)≤3/4:=by
    rwa [homogeneous_small_hair_margin_polynomial]
  exact C.actual_original_weighted_small_hair_full_homogeneous_Robin_stability hp δp δp (by positivity)
    mm (fun r hr=>(abs_le.mp (mass r hr)).1)
    (fun r hr=>quartic_amplitude_condition_from_small_amplitude hp δp (scalar r hr) amp)
    (fun r hr=>quartic_potential_lower_from_small_amplitude hp δp (scalar r hr)) gradient force κ vol G vp gp curvature

end LegacyQuarticCanonicalResponse

theorem homogeneous_small_hair_criterion_near_zero
    {P:Type*} {l:Filter P} {δ:P→ℝ} {γ h:ℝ}
    (D:Tendsto δ l (𝓝 0)) (dp:∀ᶠ s in l,0≤δ s):
    ∀ᶠ s in l,0≤δ s∧homogeneousSmallHairMargin γ (δ s)≤3/4∧h*(δ s)^2≤9/2:=by
  have M:Continuous (homogeneousSmallHairMargin γ):=by unfold homogeneousSmallHairMargin;fun_prop
  have n:homogeneousSmallHairMargin γ 0=0:=by simp [homogeneousSmallHairMargin]
  have mt:Tendsto (fun s=>homogeneousSmallHairMargin γ (δ s)) l (𝓝 0):=by
    simpa [n,Function.comp_def] using M.continuousAt.tendsto.comp D
  have ht:Tendsto (fun s=>h*(δ s)^2) l (𝓝 0):=by simpa using (D.pow 2).const_mul h
  filter_upwards [dp,mt.eventually (Iio_mem_nhds (show (0:ℝ)<3/4 by norm_num)),
    ht.eventually (Iio_mem_nhds (show (0:ℝ)<9/2 by norm_num))] with s d m a
  exact ⟨d,m.le,a.le⟩

/-- Each member is a genuine original on-shell canonical physical background.
The uniform envelope is an explicit weighted continuity requirement of
the actual family; no existence or uniform convergence is postulated
from a finite list of physical modes. -/
theorem actual_original_weighted_small_hair_family_homogeneous_stability
    {γ lam μ h κ vol G b:ℝ} (hp:0≤h) (vp:0<vol) (gp:0<G)
    {R:ℝ→ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:∀s:ℝ,LegacyQuarticPhysicalInputs (R s) γ lam μ s h m χ φ)
    (C:∀s:ℝ,LegacyQuarticCanonicalResponse (I s))
    {δ:ℝ→ℝ} (D:Tendsto δ (𝓝 b) (𝓝 0))
    (small:∀ᶠ s in 𝓝 b,0≤δ s∧
      ∀r>R s,|m (s,r)/r|≤δ s∧|φ (s,r)|≤δ s∧
        |r^2*deriv (qBFFamilySlice φ s) r|≤δ s∧
        |r*qBFQuarticForce h (φ (s,r))|≤δ s):
    ∀ᶠ s in 𝓝 b,
      0≤((C s).staticMetric.realStateResponse (C s).J.k (I s).H.dH
        (γ*(R s)*(I s).H.pH^2) (I s).H.pH κ vol G).hαα→
      ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode
        (legacyQuarticProblem (R s) γ lam μ s h m χ φ) (C s).τ κ z:=by
  have bounds:=homogeneous_small_hair_criterion_near_zero (γ:=γ) (h:=h) D (small.mono fun _ w=>w.1)
  filter_upwards [small,bounds] with s hs hb
  intro curv
  exact (C s).actual_original_uniform_small_hair_homogeneous_Robin_stability hp hb.1 hb.2.1 hb.2.2
    (fun r hr=>(hs.2 r hr).1) (fun r hr=>(hs.2 r hr).2.1)
    (fun r hr=>(hs.2 r hr).2.2.1) (fun r hr=>(hs.2 r hr).2.2.2) κ vol G vp gp curv

#print axioms LegacyQuarticCanonicalResponse.actual_original_uniform_small_hair_homogeneous_Robin_stability
#print axioms actual_original_weighted_small_hair_family_homogeneous_stability
end AdS4CFT3.Scalar.Thermal.Homogeneous
