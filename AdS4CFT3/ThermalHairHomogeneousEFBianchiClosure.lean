import AdS4CFT3.ThermalHairHomogeneousEFArealGeometry
import AdS4CFT3.ThermalHairHomogeneousBianchiCompletion

/-!
# Actual EF remaining Einstein orbit equation is fixed by Bianchi conservation

In the nonsingular EF chart the solved covariant rr and mixed
r-v trace-reversed residuals, together with symmetry, imply that
the unsolved orbit block is proportional to the orbit metric.
The solved angular block is zero. In mixed-index form the
remaining trace-reversed residual is exactly e on the two
orbit slots; its Einstein residual is -e on the two angular
slots. The genuine EF warped connection then gives radial
divergence 2e/r, including at F=0. The ordinary contracted
Bianchi conservation and true scalar stress conservation
therefore set e=0. This completes the direct EF equation
closure without relying on the singular static chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset Complex

theorem actual_EF_remaining_orbit_residual_form
    (A B E00 E01 E10 E11:ℂ) (Bn:B≠0)
    (sym:E01=E10) (rr:E11=0) (rv:E00/B-A*E10/B^2=0):
    let e:=E01/B
    E00=e*A∧E01=e*B∧E10=e*B∧E11=e*0:=by
  let e:=E01/B
  have cross:e*B=E01:=div_mul_cancel₀ _ Bn
  have diag:E00=e*A:=by
    unfold e
    field_simp [Bn] at rv ⊢
    rw [sym] at *
    linear_combination rv
  exact ⟨diag,cross.symm,sym.symm.trans cross.symm,by simpa using rr⟩

def efRadialResidualConnectionDivergence (r:ℝ) (J:EFOrbitJet) (e:ℂ):ℂ:=
  ∑ c:Coord,∑ b:Coord,
    ((efWarpedConnection r J c c b:ℂ)*residualEinstein e b (.inl 1)-
      (efWarpedConnection r J b c (.inl 1):ℂ)*residualEinstein e c b)

theorem actual_EF_radial_residual_divergence (r:ℝ) (rn:r≠0)
    (J:EFOrbitJet) (e:ℂ):
    efRadialResidualConnectionDivergence r J e=2*e/(r:ℂ):=by
  simp [efRadialResidualConnectionDivergence,Fintype.sum_sum_type,Fin.sum_univ_two,
    radial_residual_column_zero,residual_Einstein_blocks,efWarpedConnection,diagonal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem actual_EF_remaining_orbit_trace_zero (r:ℝ) (rp:0<r) (J:EFOrbitJet) (e:ℂ)
    (bianchi:efRadialResidualConnectionDivergence r J e=0):
    e=0:=by
  rw [actual_EF_radial_residual_divergence r rp.ne' J] at bianchi
  have n:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have h:=(div_eq_zero_iff.mp bianchi).resolve_right n
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

#print axioms actual_EF_remaining_orbit_residual_form
#print axioms actual_EF_remaining_orbit_trace_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
