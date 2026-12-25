import AdS4CFT3.DiskQESAngularPhysicalDualMinimumExistence
import AdS4CFT3.DiskQESAngularPrescribedDipoleDualCostEstimate

/-!
# Actual dual minimizer has a quantitative L² bound for the prescribed dipole state
The exact dual square-root cost dominates one half
the genuine squared current norm all the way to the
saturation boundary. For an independent dipole state
with (εα)²≤27/4, the explicit physical pure-angular
certificate gives a finite dual comparison cost.
The unique measured optimal current therefore obeys
‖j*‖²≤(4π/15)(εα)². This is a true norm bound for
the actual optimizing current, not an asserted
uniform pointwise non-saturation bound or proof
that its inverse slopes come from a primal graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_area_dual_density_quadratic_lower {t j k : ℝ} (T : 0<t) (J : t^2*(j^2+k^2)≤1):
    (j^2+k^2)/2≤exactAreaDualDensity t j k := by
  let B:=sqrt (1-t^2*(j^2+k^2))
  have B0:0≤B:=sqrt_nonneg _
  have B2:B^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_nonneg.mpr J)
  have B1:B≤1:=by
    apply (sq_le_sq₀ B0 zero_le_one).mp
    nlinarith only [B2,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg j) (sq_nonneg k))]
  have E:exactAreaDualDensity t j k=(j^2+k^2)/(1+B):=by
    unfold exactAreaDualDensity
    change (1-B)/t^2=_
    field_simp [T.ne',(show 0<1+B by positivity).ne']
    nlinarith only [B2]
  rw [E]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [B1])

theorem actual_weak_dual_cost_quadratic_lower (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    ‖j‖^2/2≤actualWeakAreaDualCost j := by
  rw [←real_inner_self_eq_norm_sq,actual_weak_energy_pair_integral]
  unfold actualWeakAreaDualCost
  rw [←integral_div]
  have I:=(((Lp.memLp (j 0)).integrable_mul (Lp.memLp (j 0))).add
    ((Lp.memLp (j 1)).integrable_mul (Lp.memLp (j 1)))).div_const 2
  apply integral_mono_ae I (actual_weak_area_dual_density_integrable j J)
  filter_upwards [J,ae_actual_depth] with x T X
  change (j 0 x*j 0 x+j 1 x*j 1 x)/2≤exactAreaDualDensity x.1 (j 0 x) (j 1 x)
  rw [←pow_two,←pow_two]
  exact actual_area_dual_density_quadratic_lower X.1 T

theorem actual_prescribed_dipole_dual_optimal_current_norm {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps α : ℝ} (E : 0<eps)
    (B : (eps*α)^2≤27/4):
    let F:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      ‖j‖^2≤(4*π/15)*(eps*α)^2 := by
  dsimp only
  let F:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
  let k:=compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data (eps*α))
  have K:PhysicalAffineQESDualCertificate H P F eps k:=actual_prescribed_dipole_affine_dual_certificate H P E B
  obtain ⟨j,⟨J,M⟩,U⟩:=actual_physical_affine_dual_minimum_exists_unique H P F eps ⟨k,K⟩
  have A:=actual_weak_dual_cost_quadratic_lower j J.1
  have C:=M k K
  have D:actualWeakAreaDualCost k≤(2*π/15)*(eps*α)^2:=actual_dipole_physical_dual_cost_bound B
  refine ⟨j,⟨J,M,by linarith only [A,C,D]⟩,?_⟩
  intro w W
  exact U w ⟨W.1,W.2.1⟩

#print axioms actual_weak_dual_cost_quadratic_lower
#print axioms actual_prescribed_dipole_dual_optimal_current_norm
end AdS4CFT3.DiskQES.Angular
