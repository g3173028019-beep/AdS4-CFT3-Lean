import AdS4CFT3.DiskQESAngularAffineWeakPrimalDualNoGap
import AdS4CFT3.DiskQESAngularPhysicalDualNormBounds

/-!
# Actual linear adjoint response provides the leading dual norm comparison

The true physical linear solution for a prescribed
measured affine state is the negative completed height
adjoint. Any admissible exact dual balancing the state
must have norm at least ε times the height-force norm,
by pairing against that very adjoint in the full
physical gradient space. If this actual linear current
has bounded scaled norm, its ε-scaled field is itself
a legitimate nonlinear dual comparison for sufficiently
small ε. These statements impose no nonlinear primal
attainment or symmetry of the supplied force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalLinearAffineCurrent {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2):DiskEnergyHilbert:=
  -(periodicHeightForce H P F).1

def physicalLinearCurrentScaledBound (j : DiskEnergyHilbert) (M : ℝ):Prop:=
  0≤M ∧ ∀ᵐx ∂diskMeasure,x.1^2*((j 0 x)^2+(j 1 x)^2)≤M

theorem physical_linear_current_scaled_admissible {j : DiskEnergyHilbert} {M eps : ℝ}
    (B : physicalLinearCurrentScaledBound j M) (L : eps^2*M≤1):
    PhysicalDualCurrentAdmissible (eps • j) := by
  filter_upwards [B.2,Lp.coeFn_smul eps (j 0),Lp.coeFn_smul eps (j 1)] with x X R A
  change x.1^2*(((eps • j 0:DiskGradientL2) x)^2+((eps • j 1:DiskGradientL2) x)^2)≤1
  rw [R,A,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  calc
    _=eps^2*(x.1^2*((j 0 x)^2+(j 1 x)^2)):=by ring
    _≤eps^2*M:=mul_le_mul_of_nonneg_left X (sq_nonneg eps)
    _≤1:=L

theorem actual_linear_affine_current_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {M eps : ℝ}
    (B : physicalLinearCurrentScaledBound (physicalLinearAffineCurrent H P F) M) (L : eps^2*M≤1):
    PhysicalAffineQESDualCertificate H P F eps (eps • physicalLinearAffineCurrent H P F) := by
  refine ⟨physical_linear_current_scaled_admissible B L,?_⟩
  intro u
  unfold physicalLinearAffineCurrent
  rw [real_inner_smul_left,inner_neg_left]
  change eps*(-inner ℝ (periodicHeightForce H P F) u)+eps*inner ℝ F (periodicHeightOperator H P u)=0
  rw [periodic_height_force_pair]
  ring

theorem actual_feasible_dual_norm_ge_linear_response {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0≤eps)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k):
    eps*‖periodicHeightForce H P F‖≤‖k‖ := by
  let u:=periodicHeightForce H P F
  have A:=K.2 u
  have B:=periodic_height_force_pair H P F u
  change inner ℝ u u=_ at B
  rw [real_inner_self_eq_norm_sq] at B
  have C:=abs_real_inner_le_norm k u.1
  have R:inner ℝ k u.1= -eps*‖u‖^2:=by rw [←B] at A;linarith only [A]
  rw [R,abs_mul,abs_neg,abs_of_nonneg E,abs_of_nonneg (sq_nonneg ‖u‖)] at C
  change eps*‖u‖≤‖k‖
  change eps*‖u‖^2≤‖k‖*‖u‖ at C
  by_cases Z:‖u‖=0
  · rw [Z,mul_zero];exact norm_nonneg _
  · have P0:0<‖u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm Z)
    apply le_of_mul_le_mul_right _ P0
    nlinarith only [C]

theorem actual_feasible_dual_cost_ge_linear_energy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0≤eps)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k):
    eps^2*‖periodicHeightForce H P F‖^2/2≤actualWeakAreaDualCost k := by
  have A:=actual_feasible_dual_norm_ge_linear_response H P F E k K
  have B:0≤eps*‖periodicHeightForce H P F‖:=mul_nonneg E (norm_nonneg _)
  have Q: (eps*‖periodicHeightForce H P F‖)^2≤‖k‖^2:=(sq_le_sq₀ B (norm_nonneg _)).mpr A
  rw [mul_pow] at Q
  exact (div_le_div_of_nonneg_right Q (by norm_num)).trans (actual_weak_dual_cost_quadratic_lower k K.1)

#print axioms actual_linear_affine_current_certificate
#print axioms actual_feasible_dual_cost_ge_linear_energy
end AdS4CFT3.DiskQES.Angular
