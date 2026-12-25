import AdS4CFT3.ThermalHairPolarUVSectionMomentum

/-!
# Exact cutoff Codazzi algebra in the spatial polar slot

The arbitrary growing, static, or oscillatory mode is not assigned a
pressure by a boundary Ward identity. Instead this finite-radius identity
relates the derivative definition of its canonical pressure to the other
actual cutoff components. Substitution of the true background curvature
and radial Einstein row closes the extrinsic Codazzi equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Codazzi

def pressureGeometry (r n rho z lam p k c pp cp : ℂ) :=
  (-pp/2+cp)/rho-lam*z*k/(2*n)+lam*p/(4*r^2)-z^2*c/n
def momentumGeometry (n rho r z lam c e k kp : ℂ) :=
  Section.momentumCurvature n z c e k lam-Section.outsideMomentum rho n r k kp
def shearGeometry (n rho r z p k e ep : ℂ) := Section.intrinsicShear n r z p k e-ep/rho
def backgroundDifference (f rho r : ℂ) := (f-2/r)/(2*rho)-1/r^2

/-- The intrinsic Bianchi combination includes the perturbation of the
time connection against the nonzero background mixed Ricci. -/
theorem intrinsic_spatial_Ward (n r z lam p k c e : ℂ) :
    z*Section.momentumCurvature n z c e k lam+
    (-lam*z*k/(2*n)+lam*p/(4*r^2)-z^2*c/n)-
    (1+lam/2)*Section.intrinsicShear n r z p k e+p/(2*r^2)=0 := by
  unfold Section.momentumCurvature Section.intrinsicShear;ring

/-- Here f=(DS)′/(DS), dlog=D′/D and slope=dφ/dr. The hypotheses
are precisely the genuine areal Einstein relations, not a boundary
Ward assumption. All remaining fields are independent. -/
theorem extrinsic_spatial_Ward {r d s rho : ℂ} (rn : r≠0) (dn : d≠0) (sn : s≠0) (wn : rho≠0)
    (z lam γ slope dlog f fp H J C V Cp Hp ξ t L ξp tp Lp : ℂ)
    (ld : dlog=γ*r*slope^2)
    (geom : fp=2*(d+s)/(r^2*s)-2*γ*slope^2-f*(f-dlog))
    (ein : Hp=z*J/s+2*Cp+4*γ*slope*V-f*H)
    (rad : ξp=H/2-(dlog-f/2)*ξ)
    (clock : tp=z*ξ/s^2-J/s) (ang : Lp= -d*ξ/(s*r^2)) :
    let n:=d*s;let p:=H+f*ξ+2*z*t;let pp:=Hp+fp*ξ+f*ξp+2*z*tp
    let c:=C-ξ/r+lam*L/2;let cp:=Cp-ξp/r+ξ/r^2+lam*Lp/2
    let k:=n/r^2*t-z*L;let kp:=n/r^2*(f-2/r)*t+n/r^2*tp-z*Lp
    let e:= -L;let ep:= -Lp
    z*momentumGeometry n rho r z lam c e k kp+pressureGeometry r n rho z lam p k c pp cp-
      (1+lam/2)*shearGeometry n rho r z p k e ep-p/2*backgroundDifference f rho r=
      -2*γ*slope/rho*(V-slope*ξ) := by
  dsimp only
  rw [ld] at geom rad
  rw [ein,geom,rad,clock,ang]
  unfold momentumGeometry pressureGeometry shearGeometry backgroundDifference
  rw [Section.outside_momentum_derivative]
  unfold Section.momentumCurvature Section.intrinsicShear
  field_simp [rn,dn,sn,wn] <;> ring

/-- Adding the finite scalar counterterm shifts only the pressure in
this spatial identity, by its derivative times the scalar field. -/
theorem add_matter_counter {z lam j p s a anis γ Φ rho v : ℂ} 
    (row : z*j+p-(1+lam/2)*s-a/2*anis= -2*γ*Φ/rho*v) (ct : ℂ) :
    p+ct*v=(1+lam/2)*s-z*j+a/2*anis+(-2*γ*Φ/rho+ct)*v := by
  linear_combination row

#print axioms extrinsic_spatial_Ward
end AdS4CFT3.Scalar.Thermal.Polar.UV.Codazzi
