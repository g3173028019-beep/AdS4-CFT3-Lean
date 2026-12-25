import AdS4CFT3.AnnularRTRegularBranch
import AdS4CFT3.AnnularRTWidthPeak

/-!
# A genuine connected annular profile and its two boundary circles

The same differentiable curve runs from the prescribed inner circle
through a regular waist to a distinct outer circle. Its scale is
strictly monotone across the whole meridian, excluding self-intersection.
The ratio of the *physical boundary radii* is exp(2W(a)).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem profile_reflection (a u : ℝ) (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    profile a u (π-s)+profile a u s=2*profile a u (π/2) := by
  have C := waistSpeed_cont A
  have j := intervalIntegral.integral_comp_sub_left (a:=s) (b:=π/2) (waistSpeed a) π
  simp only [waistSpeed_reflection,show π-π/2=π/2 by ring] at j
  have L := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable 0 s) (C.intervalIntegrable s (π/2))
  have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable 0 (π/2)) (C.intervalIntegrable (π/2) (π-s))
  unfold profile; linarith only [L,H,j]

theorem profile_outer_scale {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    profile a u π=u+2*halfWidth a := by
  have P := profile_reflection a u A 0
  rw [sub_zero,(boundary_scale_and_waist a u).1,(boundary_scale_and_waist a u).2] at P; linarith

def surfaceRadius (a u s : ℝ) := rho (zeta a s) (profile a u s)
def surfaceDepth (a u s : ℝ) := depth (zeta a s) (profile a u s)

theorem both_boundary_radii {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    surfaceRadius a u 0=exp u ∧ surfaceRadius a u π=exp u*exp (2*halfWidth a) ∧
    surfaceDepth a u 0=0 ∧ surfaceDepth a u π=0 := by
  simp [surfaceRadius,surfaceDepth,zeta,rho,depth,ang,profile_outer_scale A,
    (boundary_scale_and_waist a u).1,exp_add]

theorem profile_strict_mono {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) : StrictMonoOn (profile a u) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _=>(profile_d A u s).continuousAt.continuousWithinAt)
  intro s S; rw [interior_Icc] at S
  rw [(profile_d A u s).deriv]; exact waistSpeed_pos A S

theorem surface_shell {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (I : s∈Icc (0:ℝ) π) (u : ℝ) :
    (surfaceRadius a u s)^2+(surfaceDepth a u s)^2=exp (2*profile a u s) := by
  have z : zeta a s∈Icc (0:ℝ) 1 := ⟨mul_nonneg A.1.le (sin_nonneg_of_mem_Icc I),
    (mul_le_of_le_one_right A.1.le (sin_le_one s)).trans A.2.le⟩
  exact meridian_shell _ _ z

theorem surface_embedded {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    InjOn (fun s=>(surfaceRadius a u s,surfaceDepth a u s)) (Icc 0 π) := by
  intro s S t T E
  have r := congrArg Prod.fst E
  have z := congrArg Prod.snd E
  change surfaceRadius a u s=surfaceRadius a u t at r
  change surfaceDepth a u s=surfaceDepth a u t at z
  have e := surface_shell A S u; rw [r,z,surface_shell A T u] at e
  have eq := exp_injective e
  exact (profile_strict_mono A u).injOn S T (by linarith only [eq])

theorem at_turn_nonzero {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    deriv (zeta a) (π/2)=0 ∧ 0<deriv (profile a u) (π/2) := by
  rw [(tVelocity_is_derivative a (π/2)).deriv,(profile_d A u (π/2)).deriv]
  exact ⟨by simp [tVelocity],waistSpeed_pos A ⟨by positivity,by linarith only [pi_pos]⟩⟩

#print axioms surface_embedded
#print axioms both_boundary_radii
end AdS4CFT3.AnnularRT
