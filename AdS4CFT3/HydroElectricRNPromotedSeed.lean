import AdS4CFT3.HydroElectricRNVelocityEinsteinSource
/-!
# General first boundary jet of a locally boosted charged RN brane

At a chosen exterior point use the coordinate change v=t+H(r), with
H=0 there and H′=1/U, from the ingoing chart. It is a frozen background
change: it does not set the first derivatives of the fluid parameters to
zero. In particular a time derivative of mass, electric flux or velocity
contributes to radial coordinate derivatives through H′ and H″.
The two spatial gradients, expansion, vorticity and acceleration are arbitrary.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci

structure Data where
  mass : I→ℝ
  charge : I→ℝ
  vel : I→I→ℝ

/-- dv is the pulled-back ingoing-time covector. -/
def dt (U:ℝ) (i:I):ℝ := if i=0 then 1/U else if i=1 then 1 else 0
def dtSlope (U P:ℝ) (i:I):ℝ := if i=0 then -P/U^2 else 0

def shift (r n:ℝ) (d:Data) (a:I) := d.mass a/r-n*d.charge a/(2*r^2)
def shiftSlope (r n:ℝ) (d:Data) (a:I) := -d.mass a/r^2+n*d.charge a/r^3

def velocity (d:Data) (a i:I):ℝ := if i=2 ∨ i=3 then d.vel a i else 0

def coefficient (r U n:ℝ) (d:Data) (a i j:I):ℝ :=
  shift r n d a*dt U i*dt U j+
    Source.tilt r U i*velocity d a j+Source.tilt r U j*velocity d a i

def slope (r U P n:ℝ) (d:Data) (a i j:I):ℝ :=
  shiftSlope r n d a*dt U i*dt U j+
  shift r n d a*(dtSlope U P i*dt U j+dt U i*dtSlope U P j)+
  Source.tiltSlope r U P i*velocity d a j+Source.tiltSlope r U P j*velocity d a i

/-- If A_λ(r) multiplies a boundary coordinate, its derivative at the
rest point is A_k for tangential k, and A_t/U for radial k. -/
def pulled (U:ℝ) (A:I→ℝ) (k:I) := if k=0 then A 1/U else A k

def promoted (r U P n:ℝ) (d:Data):Off.H where
  d:= fun k i j=>pulled U (fun a=>coefficient r U n d a i j) k
  dd:=fun k b i j=>
    (if k=0 then pulled U (fun a=>slope r U P n d a i j) b else 0)+
    (if b=0 then pulled U (fun a=>slope r U P n d a i j) k else 0)+
    (if k=0 ∧ b=0 then -P/U^2*coefficient r U n d 1 i j else 0)

theorem dt_derivative {u:ℝ→ℝ} {r P:ℝ} (D:HasDerivAt u P r) (un:u r≠0) (i:I) :
    HasDerivAt (fun t=>dt (u t) i) (dtSlope (u r) P i) r := by
  by_cases h:i=0
  · subst i;simp only [dt,dtSlope,ite_true]
    apply ((hasDerivAt_const r (1:ℝ)).fun_div D un).congr_deriv;ring
  · simp only [dt,dtSlope,if_neg h];exact hasDerivAt_const r _

theorem shift_derivative {r:ℝ} (rn:r≠0) (n:ℝ) (d:Data) (a:I) :
    HasDerivAt (fun t=>shift t n d a) (shiftSlope r n d a) r := by
  have A:= (hasDerivAt_const r (d.mass a)).fun_div (hasDerivAt_id' r) rn
  have B:= (hasDerivAt_const r (n*d.charge a)).fun_div (((hasDerivAt_id' r).fun_pow 2).const_mul 2) (by positivity : 2*r^2≠0)
  apply (A.fun_sub B).congr_deriv;unfold shiftSlope;field_simp [rn];ring

theorem coefficient_derivative {u:ℝ→ℝ} {r P:ℝ} (D:HasDerivAt u P r) (rn:r≠0) (un:u r≠0)
    (n:ℝ) (d:Data) (a i j:I) :
    HasDerivAt (fun t=>coefficient t (u t) n d a i j) (slope r (u r) P n d a i j) r := by
  have S:=shift_derivative rn n d a
  have T:=(((S.fun_mul (dt_derivative D un i)).fun_mul (dt_derivative D un j)).fun_add
    ((Source.tilt_deriv D un i).mul_const (velocity d a j))).fun_add ((Source.tilt_deriv D un j).mul_const (velocity d a i))
  apply T.congr_deriv;unfold slope;ring

/-- Taylor consistency for a(z)(t+H(z)). In particular both cross terms
in the ordered radial/radial jet are necessary when the fluid evolves. -/
theorem radial_time_twice {a a' H H':ℝ→ℝ} {r ap bp κ κ':ℝ}
    (A:HasDerivAt a ap r) (B:HasDerivAt a' bp r) (C:HasDerivAt H κ r)
    (D:HasDerivAt H' κ' r) (a0:a' r=ap) (v:H r=0) (k:H' r=κ) :
    HasDerivAt (fun x=>a' x*H x+a x*H' x) (2*ap*κ+a r*κ') r := by
  apply ((B.fun_mul C).fun_add (A.fun_mul D)).congr_deriv;rw [a0,v,k];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint
