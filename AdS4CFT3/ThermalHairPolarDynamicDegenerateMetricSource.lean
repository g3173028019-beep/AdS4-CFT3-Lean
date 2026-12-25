import AdS4CFT3.ThermalHairPolarDynamicCommonDarkRobinMode

/-!
# Degenerate zero metric source row and complete physical Robin subspaces

At a frequency where both independent incoming columns have
zero metric source, the determinant of metric/log rows and
the determinant of metric/finite rows both vanish. If the
two BF rows independently span the scalar trace space, there
is exactly one physical zero-metric-source wave for any
prescribed complex pair (α,β), and no common dark wave.
The physical real-Robin wave direction then genuinely varies
with κ. If the BF rows lose rank there is instead a common
dark direction. The scalar quotient N/D alone cannot
distinguish these degenerate source-map geometries.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

namespace PhysicalIncomingBasis
variable {P:PhysicalWeylProblem} {z:ℂ} (C:PhysicalIncomingBasis P z)

def bfTraceDet:ℂ:=C.α 0*C.β 1-C.α 1*C.β 0

theorem common_dark_mode_zero_metric_row_iff (B:WeylBackground P) (zn:z≠0)
    (m0:C.m 0=0) (m1:C.m 1=0):
    (∃w:ℝ→Cell,WeylPacket P z 0 0 w ∧ ∃r>P.R,w r≠0)↔C.bfTraceDet=0:=by
  constructor
  · rintro ⟨w,W,n⟩
    obtain ⟨a,b,E⟩:=C.spans_original B zn W.toIncoming
    have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
    obtain ⟨_,α,β⟩:=incoming_packets_same_trace B.mupos W.toIncoming Y E
    have nonzero:a≠0∨b≠0:=by
      by_contra! h
      obtain ⟨r,hr,hz⟩:=n
      apply hz
      rw [E r hr,h.1,h.2]
      funext i;simp [waveCombine,cellCombine]
    apply two_source_kernel_iff.mpr
    exact ⟨a,b,nonzero,by simpa only [mul_comm] using α.symm,by simpa only [mul_comm] using β.symm⟩
  · intro e
    obtain ⟨a,b,n,α,β⟩:=two_source_kernel_iff.mp e
    have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
    have A:a*C.α 0+b*C.α 1=0:=by simpa only [mul_comm] using α
    have B':a*C.β 0+b*C.β 1=0:=by simpa only [mul_comm] using β
    rw [m0,m1,mul_zero,mul_zero,add_zero,A,B'] at Y
    exact ⟨_,Y.toWeyl,⟨C.r₀,C.ordinary,C.combine_nonzero_at_matching_point n⟩⟩

theorem zero_metric_row_arbitrary_scalar_traces (m0:C.m 0=0) (m1:C.m 1=0)
    (D:C.bfTraceDet≠0) (α β:ℂ):
    ∃w:ℝ→Cell,WeylPacket P z α β w:=by
  let a:ℂ:=(α*C.β 1-β*C.α 1)/C.bfTraceDet
  let b:ℂ:=(β*C.α 0-α*C.β 0)/C.bfTraceDet
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  have A:a*C.α 0+b*C.α 1=α:=by dsimp [a,b];field_simp [D];unfold bfTraceDet;ring
  have B:a*C.β 0+b*C.β 1=β:=by dsimp [a,b];field_simp [D];unfold bfTraceDet;ring
  rw [m0,m1,mul_zero,mul_zero,add_zero,A,B] at Y
  exact ⟨_,Y.toWeyl⟩

theorem zero_metric_row_scalar_traces_unique (B:WeylBackground P) (zn:z≠0)
    (m0:C.m 0=0) (m1:C.m 1=0)
    (D:C.bfTraceDet≠0) {α β:ℂ} {w v:ℝ→Cell}
    (W:WeylPacket P z α β w) (V:WeylPacket P z α β v):∀r>P.R,w r=v r:=by
  have J:=W.linear V 1 (-1)
  have Y:WeylPacket P z 0 0 (waveCombine 1 (-1) w v):=by simpa using J
  have N:∀r>P.R,waveCombine 1 (-1) w v r=0:=by
    intro r hr
    by_contra n
    have E: C.bfTraceDet=0:=(C.common_dark_mode_zero_metric_row_iff B zn m0 m1).mp ⟨_,Y,⟨r,hr,n⟩⟩
    exact D E
  exact fun r hr=>wave_combine_zero_sub w v r (N r hr)

end PhysicalIncomingBasis
#print axioms PhysicalIncomingBasis.common_dark_mode_zero_metric_row_iff
#print axioms PhysicalIncomingBasis.zero_metric_row_scalar_traces_unique
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
