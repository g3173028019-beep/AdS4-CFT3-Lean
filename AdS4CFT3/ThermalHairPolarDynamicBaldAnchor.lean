import AdS4CFT3.ThermalHairPolarDynamicUVRenormalizedEnergy
import AdS4CFT3.ThermalHairPolarDynamicCoupledEnergyCriterion

/-!
# Vacuum limit of the new finite-hair Hamiltonian chart

This fixes the finite-hair S-deformation normalization against
the hyperbolic Schwarzschild–AdS4 even gravitational and BF scalar
master equations. With p=b=0, d=1, s=r²−1−m/r,
L=λ+2+3m/r, the gravitational drift is exactly removed by the
shift −λ²(λ+2)/(rL²). The scalar BF shift is +3γrs.
The resulting potential is diagonal and reproduces the standard
positive angular gravitational term and the BF scalar remainder.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex

def baldSpeed (m r:ℝ):ℝ:=r^2-1-m/r
def baldZ (m r:ℝ):ℝ:=2*r+m/r^2
def baldL (m lam r:ℝ):ℝ:=lam+2+3*m/r

theorem vacuum_ell (m lam r:ℝ) (rn:r≠0):
    ellR r 1 (baldSpeed m r) (baldZ m r) lam=baldL m lam r:=by
  dsimp [ellR,baldSpeed,baldZ,baldL];field_simp [rn] <;> ring

theorem vacuum_coefficients {r s Z γ lam z:ℂ} (en:ell r 1 s Z lam≠0):
    formA r 1 s Z 0 0 γ lam=lam*(lam+2)/ell r 1 s Z lam ∧
    formB r 1 s Z 0 0 γ lam z=0 ∧
    formC r 1 s Z 0 γ lam=0 ∧
    formD r 1 s Z 0 0 γ lam=0 ∧
    formK r 1 s Z 0 γ lam=2*γ:=by
  simp only [formA,formB,formC,formD,formK,total,mul_zero,zero_mul,zero_pow (by norm_num:2≠0),
    zero_add,add_zero,sub_zero,one_mul,one_pow,zero_div]
  field_simp [en] <;> trivial

theorem vacuum_potential_columns {r s Z γ lam z M:ℂ} (rn:r≠0) (sn:s≠0) (zn:z≠0)
    (en:ell r 1 s Z lam≠0) (X W:ℂ):
    let u:Quad:=⟨X,W,0,0⟩
    let w:=restore r 1 s Z 0 0 γ lam z u
    gravVelocity r 1 s Z 0 0 M γ lam z w= -lam*X/(2*r*s) ∧
    scalarVelocity r 1 s Z 0 0 M γ lam z w=0 ∧
    velocity r 1 s Z 0 0 M γ lam z w 2=
      (2*z^2/(s*ell r 1 s Z lam)+lam*(2*s-lam)/(2*r^2*s*ell r 1 s Z lam))*X ∧
    velocity r 1 s Z 0 0 M γ lam z w 4=(z^2*r^2/s+lam+r^2*M)*W:=by
  dsimp only
  have g:=grav_velocity_exact (d:=1) rn sn zn (Z:=Z) (p:=0) (b:=0) (M:=M) (γ:=γ) (lam:=lam)
    (restore r 1 s Z 0 0 γ lam z ⟨X,W,0,0⟩)
  rw [read_restore sn zn] at g
  simp only [mul_zero,zero_mul,zero_div,sub_zero,add_zero,one_mul,zero_pow (by norm_num:2≠0)] at g
  refine ⟨?_,?_,?_,?_⟩
  · convert g using 1 <;> ring
  · dsimp [scalarVelocity,restore,lapseRead,velocity,pack,scalarGradientJet,offSlope]
    simp
  · dsimp [velocity,restore,lapseRead,hx,hc,hv,hp,pack,offSlope,total]
    simp only [mul_zero,zero_mul,add_zero,sub_zero,one_mul,zero_pow (by norm_num:2≠0)]
    field_simp [rn,sn,zn,en]
    dsimp [ell];ring
  · dsimp [velocity,restore,lapseRead,hx,hc,hv,hp,pack,offSlope,total]
    simp only [mul_zero,zero_mul,add_zero,sub_zero,one_mul]
    ring

def vacuumGravK (r s L lam:ℝ):ℝ:=L^2/(2*lam*s*(lam+2))
def vacuumGravD (r s lam:ℝ):ℝ:= -lam/(2*r*s)
def vacuumGravV (r s L lam z:ℝ):ℝ:=
  lam*(lam+2)/L*(2*z^2/(s*L)+lam*(2*s-lam)/(2*r^2*s*L))
def vacuumScalarK (r s γ:ℝ):ℝ:=1/(2*γ*r^2*s)
def vacuumScalarV (r s γ lam z:ℝ):ℝ:=2*γ*(z^2*r^2/s+lam-(9/4)*r^2)

def vacuumBlocks (r s L γ lam z:ℝ):RealBlocks:=
  ⟨vacuumGravK r s L lam,0,vacuumScalarK r s γ,
   vacuumGravD r s lam,0,0,0,
   vacuumGravV r s L lam z,0,vacuumScalarV r s γ lam z⟩

def vacuumGravShift (r L lam:ℝ):ℝ:= -lam^2*(lam+2)/(r*L^2)
def vacuumGravShiftJet (r L L' lam:ℝ):ℝ:=
  lam^2*(lam+2)/(r^2*L^2)+2*lam^2*(lam+2)*L'/(r*L^3)

theorem vacuum_grav_shift_derivative (m lam r:ℝ) (rn:r≠0) (en:baldL m lam r≠0):
    HasDerivAt (fun t=>vacuumGravShift t (baldL m lam t) lam)
      (vacuumGravShiftJet r (baldL m lam r) (-3*m/r^2) lam) r:=by
  have I:=hasDerivAt_id' r
  have H:HasDerivAt (baldL m lam) (-3*m/r^2) r:=by
    have j:HasDerivAt (fun t:ℝ=>3*m/t) (-3*m/r^2) r:=by
      convert (hasDerivAt_const r (3*m)).fun_div I rn using 1 <;> ring
    exact j.const_add (lam+2)
  have J:=(hasDerivAt_const r (-lam^2*(lam+2))).fun_div
    (I.fun_mul (H.fun_pow 2)) (mul_ne_zero rn (pow_ne_zero 2 en))
  convert J using 1
  field_simp [rn,en] <;> ring

theorem vacuum_grav_shift_cancels_drift {r s L lam:ℝ}
    (rn:r≠0) (sn:s≠0) (en:L≠0) (ln:lam≠0) (l2:lam+2≠0):
    vacuumGravD r s lam-vacuumGravK r s L lam*vacuumGravShift r L lam=0:=by
  dsimp [vacuumGravD,vacuumGravK,vacuumGravShift]
  field_simp [rn,sn,en,ln,l2] <;> ring

theorem vacuum_shifted_grav_potential {r s m lam z:ℝ}
    (rn:r≠0) (sn:s≠0) (en:baldL m lam r≠0) (ln:lam≠0) (l2:lam+2≠0):
    let L:=baldL m lam r
    vacuumGravV r s L lam z+vacuumGravShiftJet r L (-3*m/r^2) lam+
      2*vacuumGravShift r L lam*vacuumGravD r s lam-vacuumGravShift r L lam^2*vacuumGravK r s L lam=
      2*lam*(lam+2)/L^2*(z^2/s+lam*(lam+2)/(r^2*L)):=by
  dsimp only
  dsimp [vacuumGravV,vacuumGravShiftJet,vacuumGravShift,vacuumGravD,vacuumGravK]
  field_simp [rn,sn,en,ln,l2]
  dsimp [baldL];field_simp [rn] <;> ring

theorem vacuum_shifted_scalar_potential {r m γ lam z:ℝ}
    (rn:r≠0) (sn:baldSpeed m r≠0) (gn:γ≠0):
    vacuumScalarV r (baldSpeed m r) γ lam z+3*γ*(baldSpeed m r+r*baldZ m r)-
      (3*γ*r*baldSpeed m r)^2*vacuumScalarK r (baldSpeed m r) γ=
      2*γ*(z^2*r^2/baldSpeed m r+lam+3/4+9*m/(4*r)):=by
  dsimp [vacuumScalarV,vacuumScalarK]
  field_simp [rn,sn,gn]
  dsimp [baldSpeed,baldZ];field_simp [rn] <;> ring

theorem vacuum_shifted_positive {r m γ lam z:ℝ}
    (rp:0<r) (sp:0<baldSpeed m r) (ep:0<baldL m lam r) (gp:0<γ) (lp:0<lam)
    (mp:0≤m):
    0<2*lam*(lam+2)/(baldL m lam r)^2*(z^2/baldSpeed m r+lam*(lam+2)/(r^2*baldL m lam r)) ∧
      0<2*γ*(z^2*r^2/baldSpeed m r+lam+3/4+9*m/(4*r)):=by
  have l2:0<lam+2:=by linarith
  constructor <;> positivity

#print axioms vacuum_potential_columns
#print axioms vacuum_shifted_grav_potential
#print axioms vacuum_shifted_scalar_potential
#print axioms vacuum_shifted_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
