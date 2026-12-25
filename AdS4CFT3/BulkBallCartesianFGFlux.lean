import AdS4CFT3.BulkDiskHomogeneousGaussLaw

/-!
# Off-center ball flux for general inhomogeneous spatial FG tensor data

In Cartesian FG gauge let the transverse components of the spatial
metric perturbation be z³(A,B;B,C). The time-reflection constraint
flux below uses all three components and their horizontal derivatives.
We compute its actual Cartesian divergence, not an isotropic
specialization. Multiplication by the normalizable z³ removes
all UV denominators already at the level of the vector field.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkBallGravity

abbrev Field := ℝ→ℝ→ℝ→ℝ
def dx (f : Field) : Field := fun x y z=>deriv (fun s=>f s y z) x
def dy (f : Field) : Field := fun x y z=>deriv (fun s=>f x s z) y
def dz (f : Field) : Field := fun x y z=>deriv (fun s=>f x y s) z

structure FirstJets (f : Field) : Prop where
  X : ∀x y z,DifferentiableAt ℝ (fun s=>f s y z) x
  Y : ∀x y z,DifferentiableAt ℝ (fun s=>f x s z) y
  Z : ∀x y z,DifferentiableAt ℝ (fun s=>f x y s) z

structure SmoothJets (f : Field) : Prop where
  base : FirstJets f
  firstX : FirstJets (dx f)
  firstY : FirstJets (dy f)
  firstZ : FirstJets (dz f)

def barrier (R u v z : ℝ) := R^2-u^2-v^2-z^2
def Xflux (a b R : ℝ) (B C : Field) (x y z : ℝ) :=
  z*barrier R (x-a) (y-b) z*(dy B x y z-dx C x y z)+
    2*z*((y-b)*B x y z-(x-a)*C x y z)
def Yflux (a b R : ℝ) (A B : Field) (x y z : ℝ) :=
  z*barrier R (x-a) (y-b) z*(dx B x y z-dy A x y z)+
    2*z*((x-a)*B x y z-(y-b)*A x y z)
def Zflux (a b R : ℝ) (A C : Field) (x y z : ℝ) :=
  -barrier R (x-a) (y-b) z*(3*(A x y z+C x y z)+z*(dz A x y z+dz C x y z))-
    2*z^2*(A x y z+C x y z)

def localDefect (A B C : Field) (x y z : ℝ) :=
  z*(dx (dy B) x y z+dy (dx B) x y z-dx (dx C) x y z-dy (dy A) x y z)-
    (4*(dz A x y z+dz C x y z)+z*(dz (dz A) x y z+dz (dz C) x y z))

theorem barrier_x (a v z R x : ℝ) : HasDerivAt (fun s=>barrier R (s-a) v z) (-2*(x-a)) x := by
  apply (((((hasDerivAt_id' x).sub_const a).fun_pow 2).const_sub (R^2)).sub_const (v^2) |>.sub_const (z^2)).congr_deriv
  ring

theorem barrier_y (b u z R y : ℝ) : HasDerivAt (fun s=>barrier R u (s-b) z) (-2*(y-b)) y := by
  apply (((((hasDerivAt_id' y).sub_const b).fun_pow 2).const_sub (R^2-u^2)).sub_const (z^2)).congr_deriv
  ring

theorem barrier_z (u v z R : ℝ) : HasDerivAt (barrier R u v) (-2*z) z := by
  apply (((hasDerivAt_id' z).fun_pow 2).const_sub (R^2-u^2-v^2)).congr_deriv; ring

theorem Xflux_d {B C : Field} (J : SmoothJets B) (K : SmoothJets C) (a b R x y z : ℝ) :
    dx (Xflux a b R B C) x y z=
      -2*z*(x-a)*(dy B x y z-dx C x y z)+
      z*barrier R (x-a) (y-b) z*(dx (dy B) x y z-dx (dx C) x y z)+
      2*z*((y-b)*dx B x y z-C x y z-(x-a)*dx C x y z) := by
  have U:=((hasDerivAt_id' x).sub_const a)
  have B':= (J.base.X x y z).hasDerivAt; have C':=(K.base.X x y z).hasDerivAt
  have Q := ((((barrier_x a (y-b) z R x).const_mul z).fun_mul
    ((J.firstY.X x y z).hasDerivAt.fun_sub (K.firstX.X x y z).hasDerivAt)).fun_add
    ((B'.const_mul (y-b) |>.fun_sub (U.fun_mul C')).const_mul (2*z))).deriv
  change deriv (fun s=>Xflux a b R B C s y z) x=_
  unfold Xflux; rw [Q]; unfold dx; ring

theorem Yflux_d {A B : Field} (J : SmoothJets A) (K : SmoothJets B) (a b R x y z : ℝ) :
    dy (Yflux a b R A B) x y z=
      -2*z*(y-b)*(dx B x y z-dy A x y z)+
      z*barrier R (x-a) (y-b) z*(dy (dx B) x y z-dy (dy A) x y z)+
      2*z*((x-a)*dy B x y z-A x y z-(y-b)*dy A x y z) := by
  have U:=(hasDerivAt_id' y).sub_const b
  have A':=(J.base.Y x y z).hasDerivAt; have B':=(K.base.Y x y z).hasDerivAt
  have Q := ((((barrier_y b (x-a) z R y).const_mul z).fun_mul
    ((K.firstX.Y x y z).hasDerivAt.fun_sub (J.firstY.Y x y z).hasDerivAt)).fun_add
    ((B'.const_mul (x-a) |>.fun_sub (U.fun_mul A')).const_mul (2*z))).deriv
  change deriv (fun s=>Yflux a b R A B x s z) y=_
  unfold Yflux; rw [Q]; unfold dy; ring

theorem Zflux_d {A C : Field} (J : SmoothJets A) (K : SmoothJets C) (a b R x y z : ℝ) :
    dz (Zflux a b R A C) x y z=
      2*z*(3*(A x y z+C x y z)+z*(dz A x y z+dz C x y z))-
      barrier R (x-a) (y-b) z*(4*(dz A x y z+dz C x y z)+z*(dz (dz A) x y z+dz (dz C) x y z))-
      4*z*(A x y z+C x y z)-2*z^2*(dz A x y z+dz C x y z) := by
  have U:=hasDerivAt_id' z
  have H:=(J.base.Z x y z).hasDerivAt.fun_add (K.base.Z x y z).hasDerivAt
  have Z:=(J.firstZ.Z x y z).hasDerivAt.fun_add (K.firstZ.Z x y z).hasDerivAt
  have Q:=((((barrier_z (x-a) (y-b) z R).neg).fun_mul
    ((H.const_mul 3).fun_add (U.fun_mul Z))).fun_sub (((U.fun_pow 2).const_mul 2).fun_mul H)).deriv
  change deriv (fun s=>Zflux a b R A C x y s) z=_
  simp only [Pi.neg_apply] at Q
  unfold Zflux; rw [Q]; unfold dz; simp [Pi.neg_apply] <;> ring

theorem offcenter_divergence {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C)
    (a b R x y z : ℝ) :
    dx (Xflux a b R B C) x y z+dy (Yflux a b R A B) x y z+dz (Zflux a b R A C) x y z=
      barrier R (x-a) (y-b) z*localDefect A B C x y z := by
  rw [Xflux_d J K,Yflux_d I J,Zflux_d I K]; unfold localDefect; ring

theorem boundary_plane (A C : Field) (a b R x y : ℝ) :
    -Zflux a b R A C x y 0=3*(R^2-(x-a)^2-(y-b)^2)*(A x y 0+C x y 0) := by
  unfold Zflux barrier; ring

theorem hemisphere_flux {a b R x y z : ℝ} (S : (x-a)^2+(y-b)^2+z^2=R^2) (A B C : Field) :
    (x-a)*Xflux a b R B C x y z+(y-b)*Yflux a b R A B x y z+z*Zflux a b R A C x y z=
    -2*z*(R^2*(A x y z+C x y z)-((x-a)^2*A x y z+2*(x-a)*(y-b)*B x y z+(y-b)^2*C x y z)) := by
  have D : barrier R (x-a) (y-b) z=0 := by unfold barrier; linarith only [S]
  unfold Xflux Yflux Zflux; rw [D,←S]; ring

#print axioms offcenter_divergence
#print axioms hemisphere_flux
end AdS4CFT3.BulkBallGravity
