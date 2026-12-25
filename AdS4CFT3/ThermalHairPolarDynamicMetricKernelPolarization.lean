import AdS4CFT3.ThermalHairPolarDynamicCommonDarkRobinMode

/-!
# Complete metric-free physical polarization at a nonzero metric source row

Even when the ordinary Dirichlet determinant vanishes,
a nonzero metric source row forces a one-dimensional
kernel among the complete two-column incoming plane.
All actual metric-free waves are proportional to its
explicit original field representative. At a coincident
D=N=0 root this is the *same* dark geometric mode for
every Robin parameter, not merely an unrelated mode at
each boundary coupling.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

theorem metric_row_kernel_direction {M N a b:ℂ} (nonzero:M≠0∨N≠0)
    (h:M*a+N*b=0):
    ∃c:ℂ,a=c*N∧b=c*(-M):=by
  rcases nonzero with m|n
  · refine ⟨-b/M,?_,?_⟩
    · have e:a*M= -b*N:=by linear_combination h
      field_simp [m]
      linear_combination e
    · field_simp [m] <;> ring
  · refine ⟨a/N,?_,?_⟩
    · field_simp [n]
    · have e:b*N= -a*M:=by linear_combination h
      field_simp [n]
      linear_combination e

namespace PhysicalIncomingBasis
variable {P:PhysicalWeylProblem} {z:ℂ} (C:PhysicalIncomingBasis P z)

def metricFreeGenerator : ℝ→Cell:=waveCombine (C.m 1) (-C.m 0) (C.w 0) (C.w 1)

theorem metric_free_generator_packet :
    WeylPacket P z (-C.dirichletDet) (-C.scalarNumerator) C.metricFreeGenerator:=by
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) (C.m 1) (-C.m 0)
  have M:C.m 1*C.m 0+(-C.m 0)*C.m 1=0:=by ring
  have A:C.m 1*C.α 0+(-C.m 0)*C.α 1= -C.dirichletDet:=by unfold dirichletDet;ring
  have B:C.m 1*C.β 0+(-C.m 0)*C.β 1= -C.scalarNumerator:=by unfold scalarNumerator;ring
  rw [M,A,B] at Y
  exact Y.toWeyl

theorem metric_free_generator_nontrivial (m:C.m 0≠0∨C.m 1≠0):
    ∃r>P.R,C.metricFreeGenerator r≠0:=by
  refine ⟨C.r₀,C.ordinary,C.combine_nonzero_at_matching_point ?_⟩
  rcases m with m|m
  · exact Or.inr (neg_ne_zero.mpr m)
  · exact Or.inl m

theorem every_metric_free_wave_proportional (B:WeylBackground P) (zn:z≠0)
    (m:C.m 0≠0∨C.m 1≠0) {α β:ℂ} {w:ℝ→Cell} (W:WeylPacket P z α β w):
    ∃c:ℂ,∀r>P.R,w r=scaleWave c C.metricFreeGenerator r:=by
  obtain ⟨a,b,E⟩:=C.spans_original B zn W.toIncoming
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  obtain ⟨M,_,_⟩:=incoming_packets_same_trace B.mupos W.toIncoming Y E
  have e:C.m 0*a+C.m 1*b=0:=by simpa only [mul_comm] using M.symm
  obtain ⟨c,h,k⟩:=metric_row_kernel_direction m e
  refine ⟨c,?_⟩
  intro r hr
  rw [E r hr,h,k]
  funext i
  dsimp [waveCombine,cellCombine,metricFreeGenerator,scaleWave]
  ring

theorem coincident_root_all_robin_modes_same_dark_direction (B:WeylBackground P) (zn:z≠0)
    (m:C.m 0≠0∨C.m 1≠0) (D:C.dirichletDet=0) (N:C.scalarNumerator=0):
    WeylPacket P z 0 0 C.metricFreeGenerator ∧
      (∃r>P.R,C.metricFreeGenerator r≠0) ∧
      ∀κ:ℝ,∀α:ℂ,∀w:ℝ→Cell,WeylPacket P z α ((κ:ℂ)*α) w →
        ∃c:ℂ,∀r>P.R,w r=scaleWave c C.metricFreeGenerator r:=by
  have Y:=C.metric_free_generator_packet
  rw [D,N,neg_zero] at Y
  exact ⟨Y,C.metric_free_generator_nontrivial m,fun _ _ _ W=>C.every_metric_free_wave_proportional B zn m W⟩

end PhysicalIncomingBasis
#print axioms PhysicalIncomingBasis.coincident_root_all_robin_modes_same_dark_direction
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
