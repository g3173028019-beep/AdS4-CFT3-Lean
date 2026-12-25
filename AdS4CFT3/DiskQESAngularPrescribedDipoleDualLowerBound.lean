import AdS4CFT3.DiskQESAngularDipoleAffineDualCurrentData

/-!
# Explicit finite lower bound for the independent compact dipole source
For F=α b(t)cosφ specified independently of any
unknown surface, choose J=0 and K=ε α b(t)sinφ.
The actual saturation factor is t⁴(1−t²)K² and
t⁴(1−t²)≤4/27. Thus (ε α)²≤27/4 gives a genuine
physical dual certificate for this prescribed source,
and a finite lower bound on its complete weak
generalized entropy. This does not assert attainment
or inverse-slope curl compatibility of that particular
current; the strong source no-QES endpoint remains
distinct from this boundedness statement.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_angular_dual_weight_sharp_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0≤t^4*ang t ∧ t^4*ang t≤4/27 := by
  refine ⟨mul_nonneg (pow_nonneg T.1.le _) (ang_pos T).le,?_⟩
  unfold ang
  nlinarith only [mul_nonneg (sq_nonneg (t^2-2/3)) (show 0≤t^2+1/3 by positivity)]

theorem actual_dipole_current_sharp_saturation {β : ℝ} (B : β^2≤27/4)
    (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    t^2*((compactDipoleDualRadialCurrent t φ)^2/radialWeight t+
      (compactDipoleDualAngularCurrent β t φ)^2/angularWeight t)≤1 := by
  have U:=compact_dipole_dual_angular_current_abs_bound β t φ
  have V:(compactDipoleDualAngularCurrent β t φ)^2≤β^2:=by
    have N:=pow_le_pow_left₀ (abs_nonneg _) U 2
    rwa [sq_abs,sq_abs] at N
  have ⟨A,C⟩:=actual_angular_dual_weight_sharp_bound T
  have E:t^2*((compactDipoleDualRadialCurrent t φ)^2/radialWeight t+
      (compactDipoleDualAngularCurrent β t φ)^2/angularWeight t)=
      (t^4*ang t)*(compactDipoleDualAngularCurrent β t φ)^2:=by
    unfold compactDipoleDualRadialCurrent angularWeight
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,zero_add,div_div_eq_mul_div,div_one]
    ring
  rw [E]
  calc
    _≤(t^4*ang t)*β^2:=mul_le_mul_of_nonneg_left V A
    _≤(4/27:ℝ)*β^2:=mul_le_mul_of_nonneg_right C (sq_nonneg _)
    _≤_:=by nlinarith only [B]

theorem actual_dipole_divergence_state_source {eps : ℝ} (E : eps≠0) (α : ℝ):
    compatibleNonradialFluxSource eps compactDipoleDualRadialCurrent (compactDipoleDualAngularCurrent (eps*α))=
      compactDipoleChart α := by
  funext x
  unfold compatibleNonradialFluxSource
  rw [compact_dipole_dual_radial_div,compact_dipole_dual_angular_div]
  unfold compactDipoleChart
  simp only [zero_add]
  field_simp [E]

theorem actual_prescribed_dipole_dual_force {eps : ℝ} (E : eps≠0) (α : ℝ):
    actualCompactCurrentStateForce (actual_compact_dipole_dual_current_data (eps*α)) eps=
      diskPhysicalHeightL2 (compactDipolePhysicalGraph α) := by
  unfold actualCompactCurrentStateForce diskPhysicalHeightL2
  apply MemLp.toLp_congr
  rw [actual_dipole_divergence_state_source E α]
  exact EventuallyEq.rfl

theorem actual_prescribed_dipole_affine_dual_certificate {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps α : ℝ} (E : 0<eps)
    (B : (eps*α)^2≤27/4):
    let j:=compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data (eps*α))
    PhysicalAffineQESDualCertificate H P (diskPhysicalHeightL2 (compactDipolePhysicalGraph α)) eps j := by
  dsimp only
  rw [←actual_prescribed_dipole_dual_force E.ne' α]
  exact actual_compact_current_divergence_dual_certificate H P (actual_compact_dipole_dual_current_data (eps*α))
    E (actual_dipole_current_sharp_saturation B)

theorem actual_prescribed_dipole_affine_entropy_bounded_below {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps α : ℝ} (E : 0<eps)
    (B : (eps*α)^2≤27/4):
    ∀v:periodicPhysicalClosure H P,
      -actualWeakAreaDualCost (compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data (eps*α)))/eps≤
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (diskPhysicalHeightL2 (compactDipolePhysicalGraph α))) v eps :=
  actual_affine_qes_dual_lower_bound H P _ E _ (actual_prescribed_dipole_affine_dual_certificate H P E B)

#print axioms actual_prescribed_dipole_affine_dual_certificate
#print axioms actual_prescribed_dipole_affine_entropy_bounded_below
end AdS4CFT3.DiskQES.Angular
