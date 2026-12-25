import AdS4CFT3.ThermalBFOptical
import AdS4CFT3.ThermalFluxTraces

/-! The saturated scalar real-axis spectral loss equals the actual radial
Klein–Gordon current at *every exterior radius*, not merely a ratio of
formal Gamma factors or an extrapolation in mass. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

theorem saturated_optical_theorem (k w μ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    inwardFlux (thermalField 0 k (w:ℂ)) u=4*(bfScheme k (w:ℂ) μ).im ∧
    (bfScheme k (w:ℂ) μ).im=Real.pi/2*Real.sinh (Real.pi*w)/(Real.cosh (Real.pi*k)+Real.cosh (Real.pi*w)):=by
  let a:=aMode 0 k (w:ℂ);let b:=bMode 0 k (w:ℂ);let F:=thermalField 0 k (w:ℂ)
  obtain ⟨A,B⟩:=real_parameters (s:=0) k w zero_lt_one
  have J(x:ℝ)(X:0<x):DifferentiableAt ℝ (eulerMode a b 0) x ∧ DifferentiableAt ℝ (deriv (eulerMode a b 0)) x:=⟨(bfEuler_jets A B X).1.differentiableAt,(bfEuler_jets A B X).2.differentiableAt⟩
  have R(v:ℝ)(V:v∈Ioo (0:ℝ) 1):DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ (deriv F) v:=by
    apply weighted_regular _ _ _ (fun y Y=>(J y Y.1).1) V;exact (J v V.1).2
  obtain ⟨c,C⟩:=conserved_on w (-(9/4)) (angularSpec k) R (fun y Y=>bf_thermal_equation (by simp) Y)
  have T:Tendsto (inwardFlux F) (𝓝[<]1) (𝓝 c):=by
    apply tendsto_const_nhds.congr';filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (Ioi_mem_nhds zero_lt_one)] with t V Y;exact (C t ⟨Y,V⟩).symm
  have H:Tendsto (inwardFlux F) (𝓝[<]1) (𝓝 (w*Complex.normSq (Complex.betaIntegral a b))):=by
    change Tendsto (inwardFlux (fluxField (horizonExp (w:ℂ)) (betaMinus 0) a b 0)) _ _
    simpa only[Complex.ofReal_zero,add_zero] using horizon_current_jets (betaMinus 0) w J
  refine ⟨?_,bf_real_spectral_shape k w μ⟩
  rw[bf_unit_source_optical];exact (C u U).trans (tendsto_nhds_unique T H)
#print axioms saturated_optical_theorem
end
end AdS4CFT3.Scalar.Thermal
