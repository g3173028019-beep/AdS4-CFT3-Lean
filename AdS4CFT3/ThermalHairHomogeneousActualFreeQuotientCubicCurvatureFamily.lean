import AdS4CFT3.ThermalHairHomogeneousActualFixedEntropyCubicCurvature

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
open Set Filter
open scoped Topology

theorem actual_free_quotient_fixed_entropy_curvature_positive_near_bald
    {P:(ℝ×ℝ)→ℝ} {c₀ B₄ L:ℝ} (Bp:0<B₄)
    (D:ContDiffAt ℝ 1 P (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→
      ∀(M:RealStaticStateResponse) (p u:ℝ) (x sα:ℝ×ℝ)
        (U:PhysicalHorizonResponseCurve M p u x sα) (χref κ R:ℝ),
      0<R→0<M.N→κ=χref+z.1^2*P (z.1^2,z.2)→
      U.t=z.1→U.tangent.2=0→
      (∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s)→
      (∀ᶠ s in 𝓝 U.t,(U.source s).2=freeQuotientFixedRadiusMixedSource P χref κ R z.1 z.2 s)→
      0<M.hαα:=by
  have C:ContinuousAt (fun z:ℝ×ℝ=>(z.1^2,z.2)) (0,c₀):=by fun_prop
  have rt:Tendsto (fun z:ℝ×ℝ=>(z.1^2,z.2)) (𝓝 ((0:ℝ),c₀)) (𝓝 ((0:ℝ),c₀)):=by simpa using C.tendsto
  have coeff:=free_quotient_fixed_entropy_coeff_negative_near_bald Bp D base
  filter_upwards [coeff,rt.eventually (D.eventually (by norm_num))] with z neg dc
  intro an M p u x sα U χref κ R Rp Np zero ut fix αread jread
  exact actual_fixed_radius_free_quotient_curve_positive_curvature U Rp an Np
    (dc.differentiableAt (by norm_num)) zero ut fix αread jread neg

#print axioms actual_free_quotient_fixed_entropy_curvature_positive_near_bald
end AdS4CFT3.Scalar.Thermal.Homogeneous
