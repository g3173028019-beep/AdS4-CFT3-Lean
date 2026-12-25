import AdS4CFT3.ThermofieldHRTVariations
import AdS4CFT3.ThermofieldHRTBoundaryClocks

/-!
# On-shell radial equation and the moving-endpoint work

The regular parametrization carries constant EF energy. Its radial
canonical momentum remains finite through the turn. When the turning
depth varies while the reflection point stays at zero Schwarzschild
coordinate the two endpoint terms cancel. At a fixed physical cutoff
only Killing energy times the boundary-clock variation can survive.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

def clockMomentum (α r s : ℝ) := pV α (depth r s) (timeElement α r s) (-2*r*s)
def depthMomentum (α r s : ℝ) := -1/(depth r s^2*outgoingDen α r s)
def onForce (α r s : ℝ) := shapeForce α (depth r s) (timeElement α r s) (-2*r*s)

theorem clock_constant {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (sp : 0≤s) (hi : s<1) :
    clockMomentum α r s=turnEnergy α r := by
  unfold clockMomentum pV; rw [(tip_area_and_charge A S R sp hi).2,neg_neg]

theorem depth_momentum_formula {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (sp : 0≤s) (hi : s<1) :
    pZ α (depth r s) (timeElement α r s) (-2*r*s)=depthMomentum α r s := by
  obtain ⟨Z,P,B⟩:=tip_quantities A S R sp hi
  have rp:=zero_lt_one.trans R.1
  unfold pZ; rw [true_tip_gram A S R sp hi,sqrt_sq (by positivity)]
  unfold timeElement depthMomentum; field_simp [Z.ne',P.ne',B.ne',rp.ne']

theorem differentiable_tip_velocities {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (sp : 0≤s) (hi : s<1) :
    DifferentiableAt ℝ (timeElement α r) s ∧ DifferentiableAt ℝ (depthMomentum α r) s := by
  obtain ⟨Z,P,B⟩:=tip_quantities A S R sp hi
  have Z' := (depth_d r s).differentiableAt
  have K : DifferentiableAt ℝ (tipP α r) s := by unfold tipP; fun_prop
  have W : DifferentiableAt ℝ (PRoot α r) s := K.sqrt (ordinary_tip_positive A S R ⟨sp,hi.le⟩).ne'
  have F : DifferentiableAt ℝ (outgoingDen α r) s :=
    (differentiableAt_id.mul W).add ((differentiableAt_const _).mul (Z'.pow 2))
  exact ⟨(differentiableAt_const _).div (W.mul F) (mul_pos P B).ne',
    (differentiableAt_const _).div ((Z'.pow 2).mul F) (mul_pos (sq_pos_of_pos Z) B).ne'⟩

theorem actual_radial_EL {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (U : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (depthMomentum α r) (onForce α r s) s := by
  obtain ⟨Z,P,B⟩:=tip_quantities A S R U.1.le U.2
  obtain ⟨V,D⟩:=differentiable_tip_velocities A S R U.1.le U.2
  have rp:=zero_lt_one.trans R.1
  have K : HasDerivAt (fun t:ℝ=> -2*r*t) (-2*r) s := by
    exact (hasDerivAt_id' s).const_mul _ |>.congr_deriv (mul_one _)
  have Q : 0<radQ α (depth r s) (timeElement α r s) (-2*r*s) := by
    rw [true_tip_gram A S R U.1.le U.2]; exact sq_pos_of_pos (by positivity)
  have C : HasDerivAt (clockMomentum α r) 0 s := by
    apply (hasDerivAt_const s (turnEnergy α r)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with t T; exact clock_constant A S R T.1.le T.2
  have I : (fun t=>pZ α (depth r t) (timeElement α r t) (-2*r*t)) =ᶠ[𝓝 s] depthMomentum α r := by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with t T; exact depth_momentum_formula A S R T.1.le T.2
  have H := missing_radial_equation (depth_d r s) V.hasDerivAt K Z Q (mul_ne_zero (mul_ne_zero (by norm_num) rp.ne') U.1.ne') C (D.hasDerivAt.congr_of_eventuallyEq I)
  exact D.hasDerivAt.congr_deriv H

theorem tip_no_work {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (dr : ℝ) :
    clockMomentum α r 0*(-(1/lapse α r)*dr)+depthMomentum α r 0*dr=0 := by
  have E := physical_turn_energy A S R
  have rp:=zero_lt_one.trans R.1
  have F : lapse α r= -(turnEnergy α r)^2*r^4 := by
    have h:=E.2; unfold potential at h; field_simp [rp.ne'] at h; linarith only [h]
  have z : depth r 0=r := by simp [depth]
  rw [clock_constant A S R le_rfl zero_lt_one,F]
  unfold depthMomentum outgoingDen
  rw [z]; simp only [zero_mul,zero_add]; field_simp [rp.ne',E.1.ne']; ring

#print axioms actual_radial_EL
#print axioms tip_no_work
end AdS4CFT3.ThermofieldHRT
