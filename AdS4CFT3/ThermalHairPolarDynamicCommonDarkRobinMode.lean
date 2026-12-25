import AdS4CFT3.ThermalHairPolarDynamicIncomingCharacteristic

/-!
# Common dark physical mode at a coincident Dirichlet/Robin determinant root

At a real Dirichlet root D=0, all real Robin determinants
vanish exactly when N=0. This alone need not identify
one and the same mode. If the two-column metric source
row is nonzero, however, its one-dimensional kernel
forces simultaneous zero metric source, zero BF log
coefficient and zero BF finite coefficient. It is then
one true canonical incoming wave, independent of every
Robin parameter. The degenerate zero metric row case
must be retained separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

namespace PhysicalIncomingBasis
variable {P:PhysicalWeylProblem} {z:ℂ} (C:PhysicalIncomingBasis P z)

theorem common_dark_mode_of_coincident_roots
    (D:C.dirichletDet=0) (N:C.scalarNumerator=0)
    (m:C.m 0≠0∨C.m 1≠0):
    ∃w:ℝ→Cell,WeylPacket P z 0 0 w ∧ ∃r>P.R,w r≠0:=by
  let a:ℂ:=C.m 1
  let b:ℂ:= -C.m 0
  have M:a*C.m 0+b*C.m 1=0:=by dsimp [a,b];ring
  have A:a*C.α 0+b*C.α 1=0:=by
    dsimp [a,b] 
    unfold dirichletDet at D
    linear_combination -D
  have B:a*C.β 0+b*C.β 1=0:=by
    dsimp [a,b]
    unfold scalarNumerator at N
    linear_combination -N
  have indep:a≠0∨b≠0:=by
    rcases m with m|m
    · exact Or.inr (neg_ne_zero.mpr m)
    · exact Or.inl m
  let w:=waveCombine a b (C.w 0) (C.w 1)
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  rw [M,A,B] at Y
  exact ⟨w,Y.toWeyl,⟨C.r₀,C.ordinary,C.combine_nonzero_at_matching_point indep⟩⟩

theorem common_dark_mode_is_Robin {w:ℝ→Cell} (W:WeylPacket P z 0 0 w)
    (nonzero:∃r>P.R,w r≠0) (κ:ℝ):RealRobinMode P κ z:=
  ⟨0,w,by simpa only [mul_zero] using W,nonzero⟩

theorem common_dark_mode_iff_coincident_roots (B:WeylBackground P) (zn:z≠0)
    (m:C.m 0≠0∨C.m 1≠0):
    (∃w:ℝ→Cell,WeylPacket P z 0 0 w ∧ ∃r>P.R,w r≠0)↔
      C.dirichletDet=0∧C.scalarNumerator=0:=by
  constructor
  · rintro ⟨w,W,n⟩
    have robin:RealRobinMode P 0 z:=common_dark_mode_is_Robin W n 0
    have Z:¬DirichletFree P z:=by
      intro F
      obtain ⟨r,hr,h⟩:=n
      exact h (F W r hr)
    have D:C.dirichletDet=0:=by
      by_contra h
      exact Z ((C.dirichlet_free_iff B zn).mpr h)
    exact ⟨D,(C.robin_at_dirichlet_root B zn D 0).mp robin⟩
  · rintro ⟨D,N⟩
    exact C.common_dark_mode_of_coincident_roots D N m

end PhysicalIncomingBasis
#print axioms PhysicalIncomingBasis.common_dark_mode_iff_coincident_roots
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
