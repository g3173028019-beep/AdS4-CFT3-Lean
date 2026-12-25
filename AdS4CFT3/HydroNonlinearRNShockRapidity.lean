import AdS4CFT3.HydroNonlinearRNCompression

/-!
# Exact pressure contrast from observable relative rapidity

Differences of fluid rapidities are invariant under boosts along the
front normal. A pair of future-directed positive currents therefore
fixes the pressure contrast independently of the choice of the
shock frame. The formula is inverted on the physical square-root
branch; it supplies the central pressure in two-sided collisions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def jumpRapidity (z : ℝ) := rapidity (leftStrain z)-rapidity (rightStrain z)
def collisionRoot (d : ℝ) := (d+Real.sqrt (d^2+4))/2
def collisionContrast (u : ℝ) := collisionRoot (3*Real.sinh u/Real.sqrt 2)^2

theorem relative_hugoniot {z : ℝ} (zp : 0<z) :
    Real.sinh (jumpRapidity z)=Real.sqrt 2*(z-1)/(3*Real.sqrt z) := by
  let L:=rapidity (leftStrain z); let Y:=rapidity (rightStrain z)
  have lp:0<leftStrain z := by unfold leftStrain; positivity
  have yp:0<rightStrain z := by unfold rightStrain; positivity
  obtain ⟨sl,L2⟩:=rapidity_realizes lp
  obtain ⟨sy,Y2⟩:=rapidity_realizes yp
  change Real.sinh L^2=_ at L2; change Real.sinh Y^2=_ at Y2
  have sz:0<Real.sqrt z := Real.sqrt_pos.mpr zp
  have e:Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have h:=Real.sq_sqrt zp.le
  have A:Real.sinh L*Real.cosh Y=Real.sqrt 2*(2*z+1)/(3*Real.sqrt z) := by
    apply restore_flux_sign (mul_nonneg sl.le (Real.cosh_pos _).le) (by positivity)
    rw [mul_pow,Real.cosh_sq,L2,Y2,div_pow,mul_pow,mul_pow,h,e]
    unfold leftStrain rightStrain; field_simp [zp.ne']; ring
  have B:Real.sinh Y*Real.cosh L=Real.sqrt 2*(z+2)/(3*Real.sqrt z) := by
    apply restore_flux_sign (mul_nonneg sy.le (Real.cosh_pos _).le) (by positivity)
    rw [mul_pow,Real.cosh_sq,Y2,L2,div_pow,mul_pow,mul_pow,h,e]
    unfold leftStrain rightStrain; field_simp [zp.ne']; ring
  change Real.sinh (L-Y)=_; rw [Real.sinh_sub,A,mul_comm (Real.cosh L),B]; ring

theorem rapidity_positive {z : ℝ} (p : 1<z) : 0<jumpRapidity z := by
  have a:=relative_hugoniot (zero_lt_one.trans p)
  have f:0<Real.sqrt 2*(z-1)/(3*Real.sqrt z) := by have :=sub_pos.mpr p; have :=zero_lt_one.trans p; positivity
  exact Real.sinh_pos_iff.mp (a.symm ▸ f)

theorem collision_root_eq {d : ℝ} (dp : 0≤d) :
    0<collisionRoot d ∧ collisionRoot d^2-d*collisionRoot d=1 := by
  have e:Real.sqrt (d^2+4)^2=d^2+4 := Real.sq_sqrt (by positivity)
  unfold collisionRoot; refine ⟨by positivity,?_⟩
  linear_combination (norm:=ring) e/4

theorem positive_collision_root_unique {d x : ℝ} (dp : 0≤d) (xp : 0<x) (sol : x^2-d*x=1) :
    x=collisionRoot d := by
  obtain ⟨p,e⟩:=collision_root_eq dp
  have r:0<collisionRoot d-d := by
    have prod:collisionRoot d*(collisionRoot d-d)=1 := by linarith only [e] <;> ring_nf at *
    exact (mul_pos_iff_of_pos_left p).mp (prod.symm ▸ zero_lt_one)
  have fac:(x-collisionRoot d)*(x+(collisionRoot d-d))=0 := by linear_combination (norm:=ring) sol-e
  exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (add_pos xp r).ne')

theorem measured_contrast {u : ℝ} (up : 0<u) :
    1<collisionContrast u ∧ jumpRapidity (collisionContrast u)=u := by
  let d:=3*Real.sinh u/Real.sqrt 2; let x:=collisionRoot d
  have dp:0<d := by unfold d; have :=Real.sinh_pos_iff.mpr up; positivity
  obtain ⟨xp,e⟩:=collision_root_eq dp.le
  change x^2-d*x=1 at e
  have dx:0<d*x := mul_pos dp xp
  have c:1<x^2 := by linarith
  refine ⟨c,Real.sinh_injective ?_⟩
  change Real.sinh (jumpRapidity (x^2))=Real.sinh u
  rw [relative_hugoniot (zero_lt_one.trans c)]
  change Real.sqrt 2*(x^2-1)/(3*Real.sqrt (x^2))=Real.sinh u
  rw [Real.sqrt_sq xp.le,show x^2-1=d*x by linarith only [e]]
  unfold d; field_simp [xp.ne',show Real.sqrt 2≠0 by positivity]
  exact div_self xp.ne'

theorem pressure_contrast_unique {u z : ℝ} (up : 0<u) (zp : 1<z) (gap : jumpRapidity z=u) :
    z=collisionContrast u := by
  have p:=zero_lt_one.trans zp; have s:=Real.sqrt_pos.mpr p
  let d:=3*Real.sinh u/Real.sqrt 2
  have dp:0<d := by unfold d; have :=Real.sinh_pos_iff.mpr up; positivity
  have e:=relative_hugoniot p; rw [gap] at e
  have k:Real.sqrt z^2-d*Real.sqrt z=1 := by
    unfold d; rw [Real.sq_sqrt p.le,e]
    field_simp [s.ne',show Real.sqrt 2≠0 by positivity]; ring
  have r:=positive_collision_root_unique dp.le s k
  change z=collisionRoot d^2; rw [←r,Real.sq_sqrt p.le]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
