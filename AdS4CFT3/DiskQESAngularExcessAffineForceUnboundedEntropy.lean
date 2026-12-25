import AdS4CFT3.DiskQESAngularWeakAreaLinearCapacity
import AdS4CFT3.DiskQESAngularStrongNonuniformAffineNoQES

/-!
# Excess actual affine dipole state force makes the full generalized entropy unbounded below
The linear exact area-growth estimate is independent
of the amplitude. Along the opposite physical dipole
direction it is overwhelmed by the actual affine bulk
entropy when the source exceeds capacity. The full
nonperturbative generalized entropy is then unbounded
below, in addition to admitting no stationary weak
QES. This is a specific supplied affine state model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAffineStateEntropy (F : DiskGradientL2) (z : DiskGradientL2):ℝ:=inner ℝ F z

theorem actual_affine_entropy_excess_positive_work_no_lower_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (v : periodicPhysicalClosure H P) (I : Integrable (actualWeakTestCapacityDensity v.1) diskMeasure)
    (A : actualWeakTestCapacity v.1<eps*inner ℝ F (periodicHeightOperator H P v)):
    ¬∃m:ℝ,∀u:periodicPhysicalClosure H P,m≤actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps := by
  rintro ⟨m,M⟩
  let d:=inner ℝ F (periodicHeightOperator H P v)-actualWeakTestCapacity v.1/eps
  have D:0<d:=by
    unfold d
    rw [sub_pos]
    exact (div_lt_iff₀ E).mpr (by simpa only [mul_comm eps] using A)
  let s:=(|m|+1)/d
  have S:0<s:=div_pos (by positivity) D
  have U:=actual_weak_area_linear_capacity v.1 (-s) I
  rw [abs_neg,abs_of_nonneg S.le] at U
  have B:=M ((-s) • v)
  unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy at B
  rw [map_smul,real_inner_smul_right] at B
  change m≤weakPhysicalAreaDefect ((-s) • v.1)/eps+(-s)*inner ℝ F (periodicHeightOperator H P v) at B
  have C:m≤ -s*d:=by
    calc
      m≤_:=B
      _≤s*actualWeakTestCapacity v.1/eps+(-s)*inner ℝ F (periodicHeightOperator H P v):=
        add_le_add_left (div_le_div_of_nonneg_right U E.le) _
      _=-s*d:=by unfold d;ring
  have K:-s*d=-(|m|+1):=by unfold s;field_simp [D.ne']
  rw [K] at C
  linarith only [C,neg_abs_le m]

theorem actual_strong_dipole_affine_state_unbounded_entropy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {α eps : ℝ} (A : α≠0) (E : 0<eps):
    let v:=compactDipolePhysicalTest H P α
    let d:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
    let C:=actualWeakTestCapacity v.1
    ∃threshold≥0,∀lam:ℝ,threshold<lam→
      ¬∃m:ℝ,∀u:periodicPhysicalClosure H P,m≤
        actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (lam • d)) u eps := by
  dsimp only
  let v:=compactDipolePhysicalTest H P α
  let d:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
  let c:=actualWeakTestCapacity v.1
  have D:0<‖d‖:=norm_pos_iff.mpr (actual_compact_dipole_height_nonzero A)
  have C0:0≤c:=by
    unfold c actualWeakTestCapacity
    apply integral_nonneg_of_ae
    filter_upwards [ae_actual_depth] with x X
    exact div_nonneg (sqrt_nonneg _) X.1.le
  have B:0<eps*‖d‖^2:=mul_pos E (sq_pos_of_pos D)
  refine ⟨c/(eps*‖d‖^2),div_nonneg C0 B.le,?_⟩
  intro lam L
  apply actual_affine_entropy_excess_positive_work_no_lower_bound H P (lam • d) E v
    (compact_dipole_physical_test_capacity_integrable H P α)
  rw [compact_dipole_physical_test_height H P α]
  change c<eps*inner ℝ (lam • d) d
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  have J:c<lam*(eps*‖d‖^2):=(div_lt_iff₀ B).mp L
  nlinarith only [J]

#print axioms actual_affine_entropy_excess_positive_work_no_lower_bound
#print axioms actual_strong_dipole_affine_state_unbounded_entropy
end AdS4CFT3.DiskQES.Angular
