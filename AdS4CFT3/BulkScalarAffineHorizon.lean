import AdS4CFT3.BulkScalarCurrentJets
import AdS4CFT3.Geometry

/-!
# Affinely parametrized AdS–Rindler horizons of a boundary disk

In the future sheet s=+1 and past sheet s=−1 write r=R−s t
and (x,y,z)=r n for |n|=1 and n_z>0. The increasing (future)
affine clock is λ=t/[R(R−s t)], with λ=0 at the RT surface.
This is not the coordinate time. We verify the affineness from the
Christoffels already derived for the actual AdS metric and obtain
ξ=2π s λ k, including the normalization and the sign on either sheet.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.ScalarModularHorizon
open BulkDiskModular ScalarModularCurrent
abbrev Angle := Fin 3→ℝ

def isUnit (n : Angle) := n 0^2+n 1^2+n 2^2=1
def radius (R s t : ℝ) := R-s*t
def event (R s : ℝ) (n : Angle) (t : ℝ) := v4 t (radius R s t*n 0) (radius R s t*n 1) (radius R s t*n 2)
def tangent (s : ℝ) (n : Angle) := v4 1 (-s*n 0) (-s*n 1) (-s*n 2)
def affine (R s t : ℝ) := t/(R*radius R s t)
def clock (R s l : ℝ) := R^2*l/(1+s*R*l)
def generator (R s : ℝ) (n : Angle) (t : ℝ) : Vec := (radius R s t)^2 • tangent s n
def acceleration (R s : ℝ) (n : Angle) (t : ℝ) : Vec := (-2*s*(radius R s t)^3) • tangent s n
def slot : Fin 4→Fin 4 := ![1,2,3,0]
def connection (L z : ℝ) (v : Vec) (i : Fin 4) :=
  four (fun j=>four (fun k=>Geometry.Curvature.christoffel L z (slot i) (slot j) (slot k)*v j*v k))

theorem connection_formula (L z : ℝ) (lp : 0<L) (zp : 0<z) (v : Vec) (i : Fin 4) :
    connection L z v i= -(2*v 3*v i-(if i=3 then mink v v else 0))/z := by
  fin_cases i <;> norm_num [connection,four,slot,Geometry.Curvature.christoffel_eq L z lp.ne' zp.ne',
    Geometry.Curvature.gammaNum,Geometry.Curvature.kr,Geometry.Curvature.flat,mink] <;> ring

theorem radius_squared (R s : ℝ) (n : Angle) (t : ℝ) (N : isUnit n) :
    radiusSq (event R s n t)=(radius R s t)^2 := by
  change (radius R s t*n 0)^2+(radius R s t*n 1)^2+(radius R s t*n 2)^2=_
  unfold isUnit at N; linear_combination (radius R s t)^2*N

theorem affine_slope {R s t : ℝ} (rp : 0<R) (u : 0<radius R s t) :
    HasDerivAt (affine R s) (1/(radius R s t)^2) t := by
  have x:=hasDerivAt_id' t
  have D:=(x.const_mul s).const_sub R
  apply (x.fun_div (D.const_mul R) (mul_ne_zero rp.ne' u.ne')).congr_deriv
  unfold radius; field_simp [rp.ne',u.ne']; ring

theorem clock_slope {R s l : ℝ} (B : 1+s*R*l≠0) :
    HasDerivAt (clock R s) ((radius R s (clock R s l))^2) l := by
  have x:=hasDerivAt_id' l
  apply ((x.const_mul (R^2)).fun_div ((x.const_mul (s*R)).const_add 1) B).congr_deriv
  unfold radius clock
  generalize H : 1+s*R*l=q at B ⊢
  field_simp [B] <;> simp only [←H] <;> ring

theorem inverse_clock {R s t : ℝ} (rp : 0<R) (u : 0<radius R s t) :
    clock R s (affine R s t)=t := by
  have den : 1+s*R*affine R s t=R/radius R s t := by
    unfold affine; field_simp [rp.ne',u.ne']; unfold radius; ring
  unfold clock; rw [den]; unfold affine; field_simp [rp.ne',u.ne']

theorem inverse_affine {R s l : ℝ} (rp : 0<R) (B : 1+s*R*l≠0) :
    affine R s (clock R s l)=l := by
  have rad : radius R s (clock R s l)=R/(1+s*R*l) := by
    unfold radius clock; generalize H : 1+s*R*l=q at B ⊢
    field_simp [B] <;> simp only [←H] <;> ring
  unfold affine; rw [rad]; unfold clock; generalize H : 1+s*R*l=q at B ⊢
  field_simp [rp.ne',B] <;> ring

theorem clocked_event_jet (R s : ℝ) (n : Angle) {l : ℝ} (B : 1+s*R*l≠0) :
    HasDerivAt (fun a=>event R s n (clock R s a)) (generator R s n (clock R s l)) l := by
  apply hasDerivAt_pi.mpr
  have d:=clock_slope B
  have r:=(d.const_mul s).const_sub R
  intro i; fin_cases i
  · simpa [event,generator,tangent,v4] using d
  · apply (r.mul_const (n 0)).congr_deriv; simp [generator,tangent,v4]; ring
  · apply (r.mul_const (n 1)).congr_deriv; simp [generator,tangent,v4]; ring
  · apply (r.mul_const (n 2)).congr_deriv; simp [generator,tangent,v4]; ring

theorem clocked_velocity_jet (R s : ℝ) (n : Angle) {l : ℝ} (B : 1+s*R*l≠0) :
    HasDerivAt (fun a=>generator R s n (clock R s a)) (acceleration R s n (clock R s l)) l := by
  apply hasDerivAt_pi.mpr; intro i
  apply ((((clock_slope B).const_mul s).const_sub R).fun_pow 2 |>.mul_const (tangent s n i)).congr_deriv
  change _=(-2*s*(radius R s (clock R s l))^3)*tangent s n i
  unfold radius; ring

theorem null_generator (R s : ℝ) (n : Angle) (t : ℝ) (sg : s=1 ∨ s=-1) (N : isUnit n) :
    mink (generator R s n t) (generator R s n t)=0 := by
  rcases sg with rfl|rfl <;> simp [generator,tangent,v4,mink] <;> unfold isUnit at N <;>
    linear_combination (radius R _ t)^4*N

theorem geodesic (L R s : ℝ) (n : Angle) (t : ℝ) (lp : 0<L) (u : 0<radius R s t)
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) (i : Fin 4) :
    acceleration R s n t i+connection L (event R s n t 3) (generator R s n t) i=0 := by
  have z : 0<event R s n t 3 := mul_pos u Z
  rw [connection_formula _ _ lp z,null_generator _ _ _ _ sg N]
  simp only [ite_self,sub_zero]
  change (-2*s*(radius R s t)^3)*tangent s n i+ -(2*((radius R s t)^2*(-s*n 2))*
    ((radius R s t)^2*tangent s n i))/(radius R s t*n 2)=0
  field_simp [u.ne',Z.ne']; ring

theorem boost_affine (R s : ℝ) (n : Angle) (t : ℝ) (rp : 0<R) (u : 0<radius R s t)
    (sg : s=1 ∨ s=-1) (N : isUnit n) :
    boost R (event R s n t)=(2*π*s*affine R s t) • generator R s n t := by
  have J:=radius_squared R s n t N
  unfold boost; rw [J]
  ext i; fin_cases i <;> simp [event,generator,tangent,affine,v4] <;>
    field_simp [rp.ne',u.ne'] <;> try unfold radius
  all_goals rcases sg with rfl|rfl <;> ring

/-- Area per unit Euclidean solid angle on every smooth horizon section.
The shrinking coordinate sphere is exactly offset by the AdS conformal
factor; the transverse physical density does not depend on affine time. -/
theorem horizon_area (L R s : ℝ) (n : Angle) (t : ℝ) (u : 0<radius R s t) (Z : 0<n 2) :
    L^2/(event R s n t 3)^2*(radius R s t)^2=L^2/(n 2)^2 := by
  change L^2/(radius R s t*n 2)^2*_=_
  field_simp [u.ne',Z.ne']

#print axioms geodesic
#print axioms boost_affine
end AdS4CFT3.ScalarModularHorizon
