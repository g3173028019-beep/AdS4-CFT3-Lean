import AdS4CFT3.HydroElectricRNPromotedSeed
/-! # Radial Einstein constraints of the promoted charged seed at one gradient
The mixed r-time and r-space components are evaluated with the full
linearized coordinate Ricci contraction. No ideal-fluid conservation
equations and no radial constraint enter as premises of these identities.
-/
noncomputable section
set_option maxHeartbeats 950000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci

def expansion (d:Data) := d.vel 2 2+d.vel 3 3
def rawConstraint (r U P B n:ℝ) (d:Data) (i:I) :=
  U*Off.linearRicci (Base.metric r U P B) (promoted r U P n d) 0 i

theorem raw_time {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n:ℝ) (d:Data) :
    rawConstraint r U P B n d 1 =
      ((P*r-2*U)*r^2*expansion d+2*d.mass 1*r-n*d.charge 1)/(2*r^3) := by
  norm_num [rawConstraint,Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
    di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,promoted,pulled,coefficient,slope,
    shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,expansion,Fin.sum_univ_four]
  field_simp [rn,un];ring

theorem raw_space {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n:ℝ) (d:Data) :
    rawConstraint r U P B n d 2 =
      -((P*r-2*U)*r^2*d.vel 1 2+d.mass 2*r-n*d.charge 2)/(2*r^3) := by
  norm_num [rawConstraint,Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
    di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,promoted,pulled,coefficient,slope,
    shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,Fin.sum_univ_four]
  field_simp [rn,un];ring

def lapse (m n r:ℝ) := r^2-m/r+n^2/(4*r^2)
def lapseSlope (m n r:ℝ) := 2*r+m/r^2-n^2/(2*r^3)
def chargeLaw (n:ℝ) (d:Data) := d.charge 1+n*expansion d
def energyLaw (m:ℝ) (d:Data) := 2*d.mass 1+3*m*expansion d
def momentumLaw (m n E:ℝ) (d:Data) := 3*m*d.vel 1 2+d.mass 2-n*E

theorem lapse_slope {r:ℝ} (rn:r≠0) (m n:ℝ) : HasDerivAt (lapse m n) (lapseSlope m n r) r := by
  have R:=hasDerivAt_id' r
  have N:2*r^2≠0:=by positivity
  apply ((((R.fun_pow 2).fun_sub ((hasDerivAt_const r m).fun_div R rn)).fun_add
    ((hasDerivAt_const r (n^2)).fun_div ((R.fun_pow 2).const_mul 4) (by positivity)))).congr_deriv
  unfold lapseSlope;field_simp [rn];ring

theorem radial_thermodynamics {r:ℝ} (rn:r≠0) (m n:ℝ) :
    r*lapseSlope m n r-2*lapse m n r=3*m/r-n^2/r^2 := by
  unfold lapseSlope lapse;field_simp [rn];ring

/-- Energy projection before imposing charge conservation. It contains the
local Maxwell potential times the independent normal Maxwell constraint. -/
theorem energy_constraint {r m n:ℝ} (rn:r≠0) (un:lapse m n r≠0) (B:ℝ) (d:Data) :
    r^2*rawConstraint r (lapse m n r) (lapseSlope m n r) B n d 1=
      energyLaw m d/2-n/(2*r)*chargeLaw n d := by
  rw [raw_time rn un,mul_comm (lapseSlope m n r) r,radial_thermodynamics rn]
  unfold energyLaw chargeLaw;field_simp [rn];ring

/-- First-order mixed Maxwell term F^{rP} F_xP. E=F_xt at the boundary;
the local chemical-potential gradient and acceleration remain at finite radius. -/
def maxwellMomentum (r n E:ℝ) (d:Data) := -n/r^2*(E-(n*d.vel 1 2+d.charge 2)/r)

theorem momentum_constraint {r m n:ℝ} (rn:r≠0) (un:lapse m n r≠0) (B E:ℝ) (d:Data) :
    r^2*(rawConstraint r (lapse m n r) (lapseSlope m n r) B n d 2-maxwellMomentum r n E d/2)=
      -momentumLaw m n E d/2 := by
  rw [raw_space rn un,mul_comm (lapseSlope m n r) r,radial_thermodynamics rn]
  unfold maxwellMomentum momentumLaw;field_simp [rn];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint
