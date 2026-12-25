import AdS4CFT3.ThermalHairHomogeneousActualFreeQuotientCubicCurvatureFamily
import AdS4CFT3.ThermalHairHomogeneousUniformSmallHairFamilyStability

/-! # Genuine near-bald source-free hairy branch: homogeneous growth exclusion from cubic overlap

For a two-parameter actual free quotient family, assume the
literal measured cubic BF source ratio and its known affine
bald-slice coefficient −B₄−2c S_overlap, with B₄>0. The
actual fixed-radius/entropy curve derivative then has strictly
positive scalar curvature for sufficiently small nonzero
source-free amplitude. Combining weighted geometric smallness
(which follows from the genuine continuous quotient profiles
in the corresponding theorem) with the actual homogeneous
BF/EF spectrum excludes regular homogeneous Robin growth.
No extra scalar curvature sign or Dirichlet-free premise
is imposed.

The old named profile/overlap and C¹ readout connector remain
explicit input; no claim of full inhomogeneous or nonlinear
time-evolution stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_free_quotient_source_free_small_hair_no_homogeneous_growth
    {γ lam μ h κ vol G b c₀ B₄ L:ℝ}
    (hp:0≤h) (vp:0<vol) (gp:0<G) (Bp:0<B₄)
    {P:(ℝ×ℝ)→ℝ} (PD:ContDiffAt ℝ 1 P (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    {a c R χref:ℝ→ℝ} {m χ φ:QBFArealChart→ℝ}
    (a0:Tendsto a (𝓝 b) (𝓝 0)) (c0:Tendsto c (𝓝 b) (𝓝 c₀))
    {δ:ℝ→ℝ} (D:Tendsto δ (𝓝 b) (𝓝 0))
    (small:∀ᶠ s in 𝓝 b,0≤δ s∧
      ∀r>R s,|m (s,r)/r|≤δ s∧|φ (s,r)|≤δ s∧
        |r^2*deriv (qBFFamilySlice φ s) r|≤δ s∧
        |r*qBFQuarticForce h (φ (s,r))|≤δ s):
    ∀ᶠ s in 𝓝 b,a s≠0→
      ∀I:LegacyQuarticPhysicalInputs (R s) γ lam μ s h m χ φ,
      ∀J:LegacyQuarticCanonicalResponse I,
      ∀U:PhysicalHorizonResponseCurve
        (J.staticMetric.realStateResponse J.J.k I.H.dH (γ*R s*I.H.pH^2) I.H.pH κ vol G)
        I.H.pH (J.J.k*R s/2) (I.H.φH,R s) (vol*(R s)^2/(4*G),I.α),
      κ=χref s+(a s)^2*P ((a s)^2,c s)→
      U.t=a s→U.tangent.2=0→
      (∀ᶠ t in 𝓝 U.t,(U.state t).2=R s*Real.sqrt (R s)*t)→
      (∀ᶠ t in 𝓝 U.t,(U.source t).2=freeQuotientFixedRadiusMixedSource P (χref s) κ (R s) (a s) (c s) t)→
      ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode
        (legacyQuarticProblem (R s) γ lam μ s h m χ φ) J.τ κ z:=by
  have q:=a0.prodMk_nhds c0
  have sign:=q.eventually (actual_free_quotient_fixed_entropy_curvature_positive_near_bald Bp PD base)
  have bounds:=homogeneous_small_hair_criterion_near_zero (γ:=γ) (h:=h) D (small.mono fun _ w=>w.1)
  filter_upwards [sign,small,bounds] with s sign hs hb
  intro an I J U zero ut fix αread jread
  let M:=J.staticMetric.realStateResponse J.J.k I.H.dH (γ*R s*I.H.pH^2) I.H.pH κ vol G
  have Np:0<M.N:=mul_pos I.γpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  have curv:0<M.hαα:=sign an M I.H.pH (J.J.k*R s/2) (I.H.φH,R s)
    (vol*(R s)^2/(4*G),I.α) U (χref s) κ (R s)
    J.horizon.radius Np zero ut fix αread jread
  exact J.actual_original_uniform_small_hair_homogeneous_Robin_stability hp hb.1 hb.2.1 hb.2.2
    (fun r hr=>(hs.2 r hr).1) (fun r hr=>(hs.2 r hr).2.1)
    (fun r hr=>(hs.2 r hr).2.2.1) (fun r hr=>(hs.2 r hr).2.2.2) κ vol G vp gp curv.le

#print axioms actual_free_quotient_source_free_small_hair_no_homogeneous_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous
