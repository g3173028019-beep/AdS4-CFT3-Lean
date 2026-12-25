import AdS4CFT3.ThermalHairHomogeneousStaticRobinCriticalAlgebra

/-!
# BF logarithmic scheme covariance of the complete independent thermal matrix

If L_new=L_old−σ, then the true BF response pair
changes by β_new=β_old+σ α. Both independent
columns must transform with the same shift. The
physical mixed coupling becomes κ_new=κ_old+σ,
leaving the entire (T,j) source matrix, its determinant,
scalar response, sourced radial cross determinant
and critical coupling difference invariant. Thus the
static thermodynamic susceptibility is not a
spurious choice of the BF logarithmic scale.
This algebra applies once the actual BF scheme
transport has been established for the fields.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
namespace ThermalRobinControls
variable (M:ThermalRobinControls)

def shifted (σ:ℂ):ThermalRobinControls:=
  ⟨M.ta,M.tJ,M.αa,M.βa+σ*M.αa,M.αJ,M.βJ+σ*M.αJ⟩

theorem shifted_scalar_source (σ κ:ℂ):
    (M.shifted σ).sourceScalar (κ+σ)=M.sourceScalar κ:=by
  unfold shifted sourceScalar
  ring

theorem shifted_charge_source (σ κ:ℂ):
    (M.shifted σ).sourceCharge (κ+σ)=M.sourceCharge κ:=by
  unfold shifted sourceCharge
  ring

theorem shifted_full_matrix (σ κ:ℂ):
    (M.shifted σ).matrix (κ+σ)=M.matrix κ:=by
  unfold matrix
  rw [M.shifted_scalar_source,M.shifted_charge_source]
  rfl

theorem shifted_bilinear_W (σ:ℂ):(M.shifted σ).W=M.W:=by
  unfold shifted W
  ring

theorem shifted_dirichlet_det (σ:ℂ):(M.shifted σ).dirDet=M.dirDet:=rfl

theorem shifted_response_det (σ:ℂ):
    (M.shifted σ).responseDet=M.responseDet+σ*M.dirDet:=by
  unfold shifted responseDet dirDet
  ring

theorem shifted_constrained_critical (σ:ℂ) (ne:M.αa≠0):
    (M.shifted σ).constrainedCritical=M.constrainedCritical+σ:=by
  unfold shifted constrainedCritical
  field_simp [ne] <;> ring

theorem shifted_canonical_critical (σ:ℂ) (ne:M.dirDet≠0):
    (M.shifted σ).canonicalCritical=M.canonicalCritical+σ:=by
  unfold canonicalCritical
  rw [M.shifted_response_det,M.shifted_dirichlet_det]
  field_simp [ne] <;> ring

theorem shifted_critical_difference (σ:ℂ) (an:M.αa≠0) (dn:M.dirDet≠0):
    (M.shifted σ).canonicalCritical-(M.shifted σ).constrainedCritical=
      M.canonicalCritical-M.constrainedCritical:=by
  rw [M.shifted_canonical_critical σ dn,M.shifted_constrained_critical σ an]
  ring

theorem shifted_det_singularity (σ κ:ℂ):
    ((M.shifted σ).matrix (κ+σ)).det=0↔(M.matrix κ).det=0:=by
  rw [M.shifted_full_matrix]

end ThermalRobinControls

#print axioms ThermalRobinControls.shifted_full_matrix
#print axioms ThermalRobinControls.shifted_critical_difference
end AdS4CFT3.Scalar.Thermal.Homogeneous
