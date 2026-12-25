import AdS4CFT3.DiskQESAngularCriticalConstantRadialInfiniteArea
import AdS4CFT3.DiskQESAngularNoFeasibleDualRegularizedRunaway

/-!
# Full phase classification for independent constant radial affine state force

When the true amplitude exceeds the sharp radial
peak capacity, suppose some arbitrary full periodic
admissible current could balance the state. Scaling
it down to the exact critical amplitude would give
a uniformly subcritical comparison current. But
strict feasible comparison forces finite inverse
area of the unique physical dual optimum, whereas
the actual critical radial optimum has an infinite
area pole. Contradiction. Thus no admissible dual
current exists and original entropy is unbounded
below, with a true regularized runaway sequence.

Subcritical amplitude has a unique actual physical
QES; critical amplitude has a finite exact entropy
infimum but no original primal; supercritical
amplitude has entropy unbounded below. Trial
surfaces and dual fields in all three statements
are the full periodic physical weak space.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_scaled_current_uniform_gap {j : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (s : ℝ):
    ∀ᵐx ∂diskMeasure,1-s^2≤actualWeakDualGap (s • j) x := by
  filter_upwards [J,Lp.coeFn_smul s (j 0),Lp.coeFn_smul s (j 1)] with x A R T
  unfold actualWeakDualGap
  change 1-s^2≤1-x.1^2*(((s • j 0:DiskGradientL2) x)^2+((s • j 1:DiskGradientL2) x)^2)
  rw [R,T,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have B:x.1^2*((s*j 0 x)^2+(s*j 1 x)^2)≤s^2:=by
    calc
      _=s^2*(x.1^2*((j 0 x)^2+(j 1 x)^2)):=by ring
      _≤s^2*1:=mul_le_mul_of_nonneg_left A (sq_nonneg _)
      _=_:=mul_one _
  exact sub_le_sub_left B 1

theorem actual_supercritical_constant_radial_no_feasible_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : 1<(eps*M)^2*constantRadialPeakCapacity):
    ¬∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P
      (generalRadialDiskForce (prescribed_constant_radial_source M)) eps j := by
  rintro ⟨k,K⟩
  let x:=(eps*M)^2*constantRadialPeakCapacity
  let s:=1/sqrt x
  let e:=s*eps
  let S:=prescribed_constant_radial_source M
  let F:=generalRadialDiskForce S
  let j:=generalRadialNaturalCurrent S e
  have X:1<x:=A
  have X0:0<x:=zero_lt_one.trans X
  have R:1<sqrt x:=by
    apply (sq_lt_sq₀ zero_le_one (sqrt_nonneg _)).mp
    rw [one_pow,sq_sqrt X0.le]
    exact X
  have S0:0<s:=div_pos zero_lt_one (sqrt_pos.mpr X0)
  have S1:s<1:=(div_lt_iff₀ (sqrt_pos.mpr X0)).mpr (by simpa using R)
  have D:0<1-s^2:=sub_pos.mpr (by simpa using (sq_lt_sq₀ S0.le zero_le_one).mpr S1)
  have Q:(e*M)^2*constantRadialPeakCapacity=1:=by
    have L:s^2=1/x:=by unfold s;rw [div_pow,one_pow,sq_sqrt X0.le]
    unfold e
    rw [show (s*eps*M)^2*constantRadialPeakCapacity=s^2*x by unfold x;ring,L]
    exact div_mul_cancel₀ 1 X0.ne'
  have E0:0<e:=mul_pos S0 E
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent e (fun _=>M) t):=
    fun _ T=>actual_constant_radial_critical_gap_nonneg Q.le T
  have J:=general_radial_current_certificate H P S e G
  have U:=actual_general_radial_nonsupercritical_dual_optimal H P S E0 G
  have V:PhysicalAffineQESDualCertificate H P F e (s • k):=
    actual_affine_dual_scaled_amplitude_certificate H P F K S0.le S1.le
  have I:=actual_strict_feasible_optimal_inverse_finite_area H P F e j (s • k) J V U D
    (actual_scaled_current_uniform_gap K.1 s)
  exact actual_critical_radial_inverse_area_nonintegrable Q I

theorem actual_supercritical_constant_radial_entropy_unbounded {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : 1<(eps*M)^2*constantRadialPeakCapacity):
    ∀m:ℝ,∃u:periodicPhysicalClosure H P,actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (generalRadialDiskForce (prescribed_constant_radial_source M))) u eps<m :=
  actual_affine_no_dual_primal_unbounded_below H P _ E (actual_supercritical_constant_radial_no_feasible_dual H P E A)

theorem actual_supercritical_constant_radial_regularized_runaway {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : 1<(eps*M)^2*constantRadialPeakCapacity):
    let F:=generalRadialDiskForce (prescribed_constant_radial_source M)
    Tendsto (fun n=>physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n))
      atTop atBot :=
  actual_no_feasible_dual_primal_sequence_runaway H P _ eps (actual_supercritical_constant_radial_no_feasible_dual H P E A)

#print axioms actual_supercritical_constant_radial_no_feasible_dual
#print axioms actual_supercritical_constant_radial_entropy_unbounded
end AdS4CFT3.DiskQES.Angular
