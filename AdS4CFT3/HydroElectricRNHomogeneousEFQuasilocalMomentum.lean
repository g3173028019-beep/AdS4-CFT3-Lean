import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-!
# Actual covariant cutoff momentum in the ingoing EF chart

Use the full four-dimensional inverse and Christoffel first
variation for the homogeneous vector metric perturbation
g_{vi}=B_i/u², with g_{ui}=0. The outward unit normal on a
constant-u cutoff has covariant radial component
−1/(u√f). Its normalization has zero first variation.
This derives the mixed time-space Brown–York momentum
directly in ingoing coordinates, with no radial-gauge
transformation or an assumed cubic normal dictionary.

The other mixed-index counterterms are diagonal or
intrinsically flat in the homogeneous time-dependent
source chart; the quasilocal momentum is consequently
the off-diagonal extrinsic term, with the common
16πG=L=1 normalization and conformal cutoff factor u⁻³.
-/
noncomputable section
set_option maxHeartbeats 350000
open Matrix Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousBY

abbrev Ix:=Fin 4
abbrev T:=Matrix Ix Ix ℂ

def g (u f:ℂ):T:=!![-f/u^2,-1/u^2,0,0;-1/u^2,0,0,0;0,0,1/u^2,0;0,0,0,1/u^2]
def inv (u f:ℂ):T:=!![0,-u^2,0,0;-u^2,u^2*f,0,0;0,0,u^2,0;0,0,0,u^2]
def shift (u x y:ℂ):T:=!![0,0,x/u^2,y/u^2;0,0,0,0;x/u^2,0,0,0;y/u^2,0,0,0]
def invVar (u f x y:ℂ):T:= -(inv u f*shift u x y*inv u f)

theorem inverse_exact {u f:ℂ} (u0:u≠0):g u f*inv u f=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [g,inv,Matrix.mul_apply,Fin.sum_univ_four] <;>field_simp [u0] <;>ring

theorem inverse_tangent_exact {u f:ℂ} (u0:u≠0) (x y:ℂ):
    invVar u f x y=!![0,0,0,0;0,0,u^2*x,u^2*y;0,u^2*x,0,0;0,u^2*y,0,0]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [invVar,inv,shift,Matrix.mul_apply,Fin.sum_univ_four] <;>field_simp [u0] <;>ring

theorem radial_inverse_unchanged {u f:ℂ} (u0:u≠0) (x y:ℂ):
    invVar u f x y 1 1=0:=by rw [inverse_tangent_exact u0];rfl

def radialG (u f fp:ℂ):T:=
  !![2*f/u^3-fp/u^2,2/u^3,0,0;2/u^3,0,0,0;0,0,-2/u^3,0;0,0,0,-2/u^3]
def radialH (u x y dx dy:ℂ):T:=
  !![0,0,dx/u^2-2*x/u^3,dy/u^2-2*y/u^3;0,0,0,0;
    dx/u^2-2*x/u^3,0,0,0;dy/u^2-2*y/u^3,0,0,0]

def partialG (u f fp:ℂ) (d:Ix):T:=if d=1 then radialG u f fp else 0
def partialH (u s x y dx dy:ℂ) (d:Ix):T:=
  if d=1 then radialH u x y dx dy else if d=0 then shift u (s*x) (s*y) else 0
def lower (D:Ix→T) (a i j:Ix):ℂ:=(D i a j+D j a i-D a i j)/2
def connU (u f fp:ℂ) (i j:Ix):ℂ:=∑k:Ix,inv u f 1 k*lower (partialG u f fp) k i j
def connUVar (u f fp s x y dx dy:ℂ) (i j:Ix):ℂ:=
  ∑k:Ix,(invVar u f x y 1 k*lower (partialG u f fp) k i j+
    inv u f 1 k*lower (partialH u s x y dx dy) k i j)

theorem conn_background {u f fp:ℂ} (u0:u≠0):
    connU u f fp 2 2=f/u∧connU u f fp 3 3=f/u∧
    connU u f fp 0 2=0∧connU u f fp 0 3=0:=by
  refine ⟨?_,?_,?_,?_⟩ <;>norm_num [connU,inv,lower,partialG,radialG,Fin.sum_univ_four] <;>
    field_simp [u0] <;>ring

theorem conn_vector_time_radial {u f fp:ℂ} (u0:u≠0) (s x y dx dy:ℂ):
    connUVar u f fp s x y dx dy 0 2= f*x/u-f*dx/2∧
    connUVar u f fp s x y dx dy 0 3= f*y/u-f*dy/2:=by
  unfold connUVar
  rw [inverse_tangent_exact u0]
  constructor <;>norm_num [inv,lower,partialG,partialH,radialG,radialH,shift,Fin.sum_univ_four] <;>
    field_simp [u0] <;>ring

/-- In the induced metric the tangential inverse time row is
g_ind^{vv}=−u²/f, and δg_ind^{vx}=u² B_x/f. -/
def indInv (u f:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=!![-u^2/f,0,0;0,u^2,0;0,0,u^2]
def indShift (u x y:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=!![0,x/u^2,y/u^2;x/u^2,0,0;y/u^2,0,0]
def indInvVar (u f x y:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
  -(indInv u f*indShift u x y*indInv u f)

lemma induced_time_row {u f:ℂ} (u0:u≠0) (f0:f≠0) (x y:ℂ):
    indInvVar u f x y 0 1=u^2*x/f∧indInvVar u f x y 0 2=u^2*y/f:=by
  constructor <;>norm_num [indInvVar,indInv,indShift,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp [u0,f0] <;>ring

def momentumX (u f fp r s x y dx dy:ℂ):ℂ:=
  -2/u^3*((indInv u f 0 0)*connUVar u f fp s x y dx dy 0 2/(u*r)+
      (indInvVar u f x y 0 1)*connU u f fp 2 2/(u*r))
def momentumY (u f fp r s x y dx dy:ℂ):ℂ:=
  -2/u^3*((indInv u f 0 0)*connUVar u f fp s x y dx dy 0 3/(u*r)+
      (indInvVar u f x y 0 2)*connU u f fp 3 3/(u*r))

theorem genuine_mixed_momentum {u f r:ℂ} (u0:u≠0) (f0:f≠0) (r0:r≠0)
    (fp s x y dx dy:ℂ):
    momentumX u f fp r s x y dx dy= -dx/(u^2*r)∧
    momentumY u f fp r s x y dx dy= -dy/(u^2*r):=by
  have B:=conn_background (fp:=fp) (f:=f) u0
  have D:=conn_vector_time_radial (f:=f) (fp:=fp) u0 s x y dx dy
  have I:=induced_time_row u0 f0 x y
  unfold momentumX momentumY
  rw [B.1,B.2.1,D.1,D.2,I.1,I.2]
  constructor <;>norm_num [indInv] <;>field_simp [u0,f0,r0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousBY
