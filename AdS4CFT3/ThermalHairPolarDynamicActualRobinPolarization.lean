import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Actual Robin eigenspace at a Dirichlet-free real crossing

At a source determinant crossing with invertible metric/BF
Dirichlet source matrix, every original nonzero Robin mode
has nonzero logarithmic scalar source α. The unique
normalized incoming wave gives its complete physical
polarization; all five original perturbation components
are α times that single solution throughout the exterior.
This is geometric eigenspace simplicity, independent of
the analytic multiplicity of the determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

theorem actual_robin_eigenmode_scale {P:PhysicalWeylProblem} {z:ℂ} {κ:ℝ}
    (D:DirichletFree P z) {w:ℝ→Cell} (W:WeylPacket P z 1 (κ:ℂ) w)
    {α:ℂ} {u:ℝ→Cell} (U:WeylPacket P z α ((κ:ℂ)*α) u):
    ∀r>P.R,u r=scaleWave α w r:=by
  have V:WeylPacket P z α ((κ:ℂ)*α) (scaleWave α w):=by
    simpa only [mul_one,mul_comm] using W.scale α
  have Y:=U.linear V 1 (-1)
  have Z:WeylPacket P z 0 0 (waveCombine 1 (-1) u (scaleWave α w)):=by
    simpa using Y
  intro r hr
  exact wave_combine_zero_sub u (scaleWave α w) r (D Z r hr)

theorem actual_robin_nonzero_amplitude {P:PhysicalWeylProblem} {z:ℂ} {κ:ℝ}
    (D:DirichletFree P z) {α:ℂ} {u:ℝ→Cell}
    (U:WeylPacket P z α ((κ:ℂ)*α) u)
    (nonzero:∃r>P.R,u r≠0):α≠0:=by
  intro h
  rw [h,mul_zero] at U
  obtain ⟨r,hr,n⟩:=nonzero
  exact n (D U r hr)

theorem AnalyticIncomingSource.actual_robin_unique_polarization {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) {a κ:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0) (R:RealRobinMode P κ (a:ℂ)):
    ∃w:ℝ→Cell,WeylPacket P (a:ℂ) 1 (κ:ℂ) w ∧ (∃r>P.R,w r≠0) ∧
      ∀α:ℂ,∀u:ℝ→Cell,WeylPacket P (a:ℂ) α ((κ:ℂ)*α) u→
        ∀r>P.R,u r=scaleWave α w r:=by
  have free:DirichletFree P (a:ℂ):=(C.dirichlet_free_iff B ap).mpr D
  obtain ⟨w,W⟩:=C.response_solved ap D
  have β: C.response (a:ℂ)=(κ:ℂ):=
    (real_robin_mode_iff_weyl B.mupos free ⟨w,W⟩).mp R
  rw [β] at W
  exact ⟨w,W,unit_packet_nonzero B.mupos W,fun _ _ U=>actual_robin_eigenmode_scale free W U⟩

#print axioms AnalyticIncomingSource.actual_robin_unique_polarization
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
