import AdS4CFT3.DiskQESAngularCompactPhysicalTestCapacity
import AdS4CFT3.DiskQESAngularCompactDipoleHeightNonzero

/-!
# Explicit actual nonuniform affine state with no full weak QES
A sufficiently large amplitude multiple of the genuine
physical dipole height defines a measured nonuniform
affine state force. Its work along the actual same
dipole test exceeds the maximal exact geometric area
capacity. Consequently no exact weak QES exists for
this supplied state model anywhere in the complete
periodic physical space, irrespective of smoothness,
nonradial mode mixing or finite-slope assumptions.
This illustrates a true strong-source obstruction
for the affine model, not a claim about arbitrary QFT
states or entropy beyond the specified model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def compactDipolePhysicalTest {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (α : ℝ):periodicPhysicalClosure H P:=
  ⟨diskEnergyVector (compactDipolePhysicalGraph α),
    periodic_gradient_mem H P (compactDipolePhysicalGraph α) (compact_dipole_chart_periodic α)⟩

theorem compact_dipole_physical_test_height {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (α : ℝ):
    periodicHeightOperator H P (compactDipolePhysicalTest H P α)=diskPhysicalHeightL2 (compactDipolePhysicalGraph α):=
  periodic_height_operator_actual H P (compactDipolePhysicalGraph α) (compact_dipole_chart_periodic α)

theorem compact_dipole_physical_test_capacity_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (α : ℝ):
    Integrable (actualWeakTestCapacityDensity (compactDipolePhysicalTest H P α).1) diskMeasure:=
  actual_compact_physical_test_capacity_integrable (compact_dipole_chart_contDiff α)
    (compact_dipole_chart_periodic α) (by norm_num : 0<(1/4:ℝ)) (by norm_num : (3/4:ℝ)<1)
    (compact_dipole_chart_support α)

theorem actual_strong_dipole_affine_state_no_exact_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {α eps : ℝ} (A : α≠0) (E : 0<eps):
    let v:=compactDipolePhysicalTest H P α
    let d:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
    let C:=actualWeakTestCapacity v.1
    ∃threshold≥0,∀lam:ℝ,threshold<lam→
      ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (lam • d) eps=0 := by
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
  have L0:0<lam:=(div_nonneg C0 B.le).trans_lt L
  apply actual_exact_qes_no_solution_of_excess_state_work H P (lam • d) E.ne' v
    (compact_dipole_physical_test_capacity_integrable H P α)
  rw [compact_dipole_physical_test_height H P α]
  change c< |eps*inner ℝ (lam • d) d|
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity)]
  have J: c<lam*(eps*‖d‖^2):=(div_lt_iff₀ B).mp L
  nlinarith only [J]

#print axioms actual_strong_dipole_affine_state_no_exact_qes
end AdS4CFT3.DiskQES.Angular
