import AdS4CFT3.ThermalHairHomogeneousStaticForcedLinearity
import AdS4CFT3.ThermalHairHomogeneousCompletePhysicalSourceSpectrum

/-!
# Exact superposition of the physical strong BF static source pair

The actual static family has two independent regular tip
data, scalar amplitude a and conserved thermal J. Both BF
variables are linear in the genuine optical pair. We prove
addition and scaling at the level of the exact strong
logarithmic normal and finite response conditions, and
identify the true combined scalar master and optical
normal on the entire exterior. This licenses a genuine
two-control static boundary response matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_BF_trace_linear_pair {μ:ℝ} {s:ℝ→ℝ} {ψ η ψ' η':ℝ→ℂ}
    {α β A B:ℂ} (F:HomogeneousBFTrace μ s ψ η α β)
    (G:HomogeneousBFTrace μ s ψ' η' A B) (c d:ℂ):
    HomogeneousBFTrace μ s (staticScalarCombine c d ψ ψ') (staticScalarCombine c d η η')
      (c*α+d*A) (c*β+d*B):=by
  constructor
  · have H:=(F.response.const_mul c).add (G.response.const_mul d)
    apply H.congr'
    filter_upwards with r
    unfold staticScalarCombine homogeneousBFValue
    ring
  · have H:=(F.normal.const_mul c).add (G.normal.const_mul d)
    have Z:Tendsto (fun r=>c*(dynBFLog μ r*(homogeneousBFNormal s ψ η r-α))+
        d*(dynBFLog μ r*(homogeneousBFNormal s ψ' η' r-A))) atTop (𝓝 0):=by
      simpa only [mul_zero,add_zero] using H
    apply Z.congr'
    filter_upwards with r
    unfold staticScalarCombine homogeneousBFNormal homogeneousBFValue
    ring

theorem static_scalar_master_linear_pair {P:PhysicalWeylProblem} {v w:ℝ→ℂ}
    (V:∀r>P.R,DifferentiableAt ℝ v r) (W:∀r>P.R,DifferentiableAt ℝ w r) (c d:ℂ)
    {r:ℝ} (hr:P.R<r):
    masterField (staticScalarCombine c d v w) r=
      staticScalarCombine c d (masterField v) (masterField w) r∧
    masterOpticalNormal (realLift P.s) (staticScalarCombine c d v w) (deriv (staticScalarCombine c d v w)) r=
      staticScalarCombine c d (masterOpticalNormal (realLift P.s) v (deriv v))
        (masterOpticalNormal (realLift P.s) w (deriv w)) r:=by
  constructor
  · unfold masterField staticScalarCombine
    ring
  · unfold masterOpticalNormal scalarMomentum
    rw [(staticScalarCombine_derivative c d V W hr).deriv]
    unfold staticScalarCombine
    ring

theorem actual_static_BF_trace_linear_pair {P:PhysicalWeylProblem} {v w:ℝ→ℂ}
    (V:∀r>P.R,DifferentiableAt ℝ v r) (W:∀r>P.R,DifferentiableAt ℝ w r)
    {α β A B:ℂ} (F:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β)
    (G:HomogeneousBFTrace P.mu P.s (masterField w) (masterOpticalNormal (realLift P.s) w (deriv w)) A B)
    (c d:ℂ):
    HomogeneousBFTrace P.mu P.s (masterField (staticScalarCombine c d v w))
      (masterOpticalNormal (realLift P.s) (staticScalarCombine c d v w) (deriv (staticScalarCombine c d v w)))
      (c*α+d*A) (c*β+d*B):=by
  apply homogeneous_BF_trace_exterior_congr (homogeneous_BF_trace_linear_pair F G c d) (R:=P.R)
  intro r hr
  obtain ⟨E,F⟩:=static_scalar_master_linear_pair (P:=P) V W c d hr
  exact ⟨E.symm,F.symm⟩

theorem static_scalar_eq_on_BF_congr {P:PhysicalWeylProblem} {v w:ℝ→ℂ}
    (V:∀r>P.R,DifferentiableAt ℝ v r) (E:EqOn v w (Ici P.R))
    {α β:ℂ} (H:HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) α β):
    HomogeneousBFTrace P.mu P.s (masterField w) (masterOpticalNormal (realLift P.s) w (deriv w)) α β:=by
  apply homogeneous_BF_trace_exterior_congr H (R:=P.R)
  intro r hr
  have D:HasDerivAt w (deriv v r) r:=by
    apply (V r hr).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (E (mem_Ici.mpr (show P.R<t from ht).le)).symm
  have e:v r=w r:=E hr.le
  unfold masterField masterOpticalNormal scalarMomentum
  rw [e,D.deriv]
  exact ⟨rfl,rfl⟩

#print axioms homogeneous_BF_trace_linear_pair
#print axioms actual_static_BF_trace_linear_pair
#print axioms static_scalar_eq_on_BF_congr
end AdS4CFT3.Scalar.Thermal.Homogeneous
