import AdS4CFT3.HydroElectricRNMassChargeConstraint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Maxwell normal constraint: true electric flux of the uniformly boosted seed

For a normalized boundary timelike velocity, the tangential inverse metric
annihilates its covector. Raising the two indices of the RN electric field
therefore yields the convected Gauss charge n u^μ, independently of cutoff.
The determinant and boost normalization can be checked on arbitrary velocity,
not just a static radial field.
-/
noncomputable section
set_option maxHeartbeats 440000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Maxwell

abbrev Bd:=Fin 3
def eps (i:Bd):ℝ := if i=0 then -1 else 1
def down (u:Bd→ℝ) (i:Bd) := eps i*u i
def normU (u:Bd→ℝ) := ∑i,u i*down u i
def project (u:Bd→ℝ) (i j:Bd):ℝ := (if i=j then eps i else 0)+u i*u j

theorem eps_sq (i:Bd) : eps i*eps i=1 := by unfold eps;split_ifs <;>norm_num

theorem annihilates {u:Bd→ℝ} (unit:normU u= -1) (i:Bd) :
    (∑j,project u i j*down u j)=0 := by
  simp only [project,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,mul_assoc,←Finset.mul_sum]
  change eps i*down u i+u i*normU u=0
  rw [unit];unfold down;simp only [←mul_assoc,eps_sq,one_mul,mul_neg,mul_one,add_neg_cancel]

/-- The nonzero contributions g^{μr}g^{rν}F_rν + g^{μν}g^{rr}F_νr
to the outward charge flux. Purely hydrodynamic derivative corrections
to F_μν enter the normal flux divergence first at two boundary derivatives. -/
def raisedNormal (r U n:ℝ) (u:Bd→ℝ) (i:Bd) :=
  ∑j,(u i*u j*(-n/r^2*down u j)+project u i j/r^2*U*(n/r^2*down u j))

theorem physical_charge_flux {r:ℝ} (rn:r≠0) (U n:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i:Bd) :
    r^2*raisedNormal r U n u i=n*u i := by
  have E:raisedNormal r U n u i=
      (-n*u i/r^2)*normU u+(n*U/r^4)*(∑j,project u i j*down u j) := by
    unfold raisedNormal normU;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;field_simp [rn] <;>ring
  rw [E,annihilates unit,unit];field_simp [rn];ring

/-- Covariant EF metric in (r,t,x,y) for an arbitrary velocity with
upper components (t,x,y); its determinant is independent of the rest frame. -/
def metric (r U t x y:ℝ):Matrix (Fin 4) (Fin 4) ℝ :=
  let p:=r^2-U
  !![0,t,-x,-y; t,-r^2+p*t^2,-p*t*x,-p*t*y;
     -x,-p*t*x,r^2+p*x^2,p*x*y; -y,-p*t*y,p*x*y,r^2+p*y^2]

theorem determinant (r U t x y:ℝ) : (metric r U t x y).det=
    r^4*(-t^2+x^2+y^2) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Matrix.det_fin_three,Fin.sum_univ_four,metric,Matrix.submatrix_apply,Fin.succAbove]
  ring

theorem volume_density {r:ℝ} (rp:0<r) (U t x y:ℝ) (unit:t^2-x^2-y^2=1) :
    Real.sqrt (-(metric r U t x y).det)=r^2 := by
  rw [determinant,show -t^2+x^2+y^2= -1 by linarith only [unit]]
  rw [show -(r^4*(-1))=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg r)]

def unitVelocity (x y:ℝ):Bd→ℝ := ![Real.sqrt (1+x^2+y^2),x,y]

theorem unit_velocity (x y:ℝ) : normU (unitVelocity x y)= -1 := by
  have s:=Real.sq_sqrt (show 0≤1+x^2+y^2 by positivity)
  norm_num [normU,unitVelocity,down,eps,Fin.sum_univ_three]
  nlinarith only [s]

/-- At a local rest point, the time component of the normalized velocity
has no first variation. This is essential when differentiating √−g F^{tr}. -/
theorem velocity_time_deriv (a b:ℝ) :
    HasDerivAt (fun s:ℝ=>unitVelocity (s*a) (s*b) 0) 0 0 := by
  have A:= (hasDerivAt_id' (0:ℝ)).mul_const a;have B:=(hasDerivAt_id' (0:ℝ)).mul_const b
  have c:=(((A.fun_pow 2).const_add 1).fun_add (B.fun_pow 2)).sqrt (by norm_num)
  simpa [unitVelocity] using c

def localCurrent (r U n dn ax ay:ℝ) (i:Bd) (s:ℝ) :=
  r^2*raisedNormal r U (n+s*dn) (unitVelocity (s*ax) (s*ay)) i

theorem true_current_time {r:ℝ} (rn:r≠0) (U n dn ax ay:ℝ) :
    HasDerivAt (localCurrent r U n dn ax ay 0) dn 0 := by
  have N:HasDerivAt (fun s:ℝ=>n+s*dn) dn 0:=AdS4CFT3.Renyi.Shape.Tensor.lin _ _
  have D:HasDerivAt (fun s:ℝ=>(n+s*dn)*unitVelocity (s*ax) (s*ay) 0) dn 0:=by
    apply (N.fun_mul (velocity_time_deriv ax ay)).congr_deriv;norm_num [unitVelocity]
  apply D.congr_of_eventuallyEq;filter_upwards with s;exact physical_charge_flux rn U _ (unit_velocity _ _) 0

theorem true_current_space {r:ℝ} (rn:r≠0) (U n dn ax ay:ℝ) :
    HasDerivAt (localCurrent r U n dn ax ay 1) (n*ax) 0 ∧
    HasDerivAt (localCurrent r U n dn ax ay 2) (n*ay) 0 := by
  have N:HasDerivAt (fun s:ℝ=>n+s*dn) dn 0:=AdS4CFT3.Renyi.Shape.Tensor.lin _ _
  constructor
  · have D:=N.fun_mul ((hasDerivAt_id' (0:ℝ)).mul_const ax)
    apply (D.congr_deriv (by ring: _=n*ax)).congr_of_eventuallyEq
    filter_upwards with s;exact physical_charge_flux rn U _ (unit_velocity _ _) 1
  · have D:=N.fun_mul ((hasDerivAt_id' (0:ℝ)).mul_const ay)
    apply (D.congr_deriv (by ring: _=n*ay)).congr_of_eventuallyEq
    filter_upwards with s;exact physical_charge_flux rn U _ (unit_velocity _ _) 2

theorem normal_constraint {r:ℝ} (rn:r≠0) (U n:ℝ) (d:Data) :
    deriv (localCurrent r U n (d.charge 1) (d.vel 1 2) (d.vel 1 3) 0) 0+
    deriv (localCurrent r U n (d.charge 2) (d.vel 2 2) (d.vel 2 3) 1) 0+
    deriv (localCurrent r U n (d.charge 3) (d.vel 3 2) (d.vel 3 3) 2) 0=chargeLaw n d := by
  rw [(true_current_time rn ..).deriv,(true_current_space rn ..).1.deriv,(true_current_space rn ..).2.deriv]
  unfold chargeLaw expansion;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Maxwell
