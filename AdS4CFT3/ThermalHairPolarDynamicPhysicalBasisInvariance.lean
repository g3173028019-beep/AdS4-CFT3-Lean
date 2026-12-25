import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Basis-independence of actual physical source spectrum and normalized Weyl response

Two different complete independently normalized physical
incoming bases may use different ordinary matching radii,
horizon amplitudes or analytic columns. Their individual
determinants need not agree as functions, but their
characteristic zero sets and the actual normalized scalar
Weyl response coincide. This follows from the original
five-field kernel criterion and physical uniqueness,
not an assumed nonsingular source basis transformation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

theorem PhysicalIncomingBasis.dirichlet_root_invariant {P:PhysicalWeylProblem} {z:ℂ}
    (B:WeylBackground P) (zn:z≠0) (C V:PhysicalIncomingBasis P z):
    C.dirichletDet=0↔V.dirichletDet=0:=by
  have e:C.dirichletDet≠0↔V.dirichletDet≠0:=
    (C.dirichlet_free_iff B zn).symm.trans (V.dirichlet_free_iff B zn)
  exact not_iff_not.mp e

theorem PhysicalIncomingBasis.robin_root_invariant {P:PhysicalWeylProblem} {z:ℂ}
    (B:WeylBackground P) (zn:z≠0) (C V:PhysicalIncomingBasis P z) (κ:ℝ):
    C.robinDet κ=0↔V.robinDet κ=0:=
  (C.robin_mode_iff_det_zero B zn κ).symm.trans (V.robin_mode_iff_det_zero B zn κ)

theorem PhysicalIncomingBasis.unit_response_invariant {P:PhysicalWeylProblem} {z:ℂ}
    (B:WeylBackground P) (zn:z≠0) (C V:PhysicalIncomingBasis P z)
    (D:C.dirichletDet≠0):C.unitScalarResponse=V.unitScalarResponse:=by
  have free:DirichletFree P z:=(C.dirichlet_free_iff B zn).mpr D
  have d:V.dirichletDet≠0:=(V.dirichlet_free_iff B zn).mp free
  obtain ⟨w,W⟩:=C.unit_response_solved D
  obtain ⟨v,U⟩:=V.unit_response_solved d
  exact (dirichlet_free_weyl_unique free W U).1

theorem AnalyticIncomingSource.physical_response_basis_invariant {P:PhysicalWeylProblem}
    (B:WeylBackground P) (C V:AnalyticIncomingSource P) {z:ℂ} (zp:0<z.re)
    (d:C.dirichletDet z≠0):C.response z=V.response z:=by
  have free:DirichletFree P z:=(C.dirichlet_free_iff B zp).mpr d
  obtain ⟨w,W⟩:=C.response_solved zp d
  obtain ⟨v,U⟩:=V.response_solved zp ((V.dirichlet_free_iff B zp).mp free)
  exact (dirichlet_free_weyl_unique free W U).1

#print axioms AnalyticIncomingSource.physical_response_basis_invariant
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
