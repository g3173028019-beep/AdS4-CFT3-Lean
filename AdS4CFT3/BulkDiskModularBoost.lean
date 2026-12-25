import AdS4CFT3.DiskQESArea

/-!
# The geometric vacuum modular generator of the AdS₄ ball wedge

In Lorentzian Poincaré coordinates (t,x,y,z) the local geometric
modular flow in the AdS vacuum is the normalized boost of the
hemisphere bifurcation surface. We verify the Killing equation of
the actual metric for arbitrary tangent vectors, not only its
t=0 time component. The 2π coefficient is checked directly on
the two unit normal vectors of the physical hemisphere.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular

abbrev Vec := Fin 4→ℝ
def v4 (a b c d : ℝ) : Vec := ![a,b,c,d]
def mink (U V : Vec) := -U 0*V 0+U 1*V 1+U 2*V 2+U 3*V 3
def metric (L : ℝ) (X U V : Vec) := L^2/(X 3)^2*mink U V
def radiusSq (X : Vec) := (X 1)^2+(X 2)^2+(X 3)^2
def line (X U : Vec) (s : ℝ) (i : Fin 4) := X i+s*U i
def boost (R : ℝ) (X : Vec) : Vec :=
  v4 (π/R*(R^2-(X 0)^2-radiusSq X)) (-2*π/R*X 0*X 1) (-2*π/R*X 0*X 2) (-2*π/R*X 0*X 3)
def boostJet (R : ℝ) (X U : Vec) : Vec :=
  v4 (-2*π/R*(X 0*U 0+X 1*U 1+X 2*U 2+X 3*U 3))
    (-2*π/R*(U 0*X 1+X 0*U 1)) (-2*π/R*(U 0*X 2+X 0*U 2)) (-2*π/R*(U 0*X 3+X 0*U 3))
def metricJet (L : ℝ) (X K U V : Vec) := -2*L^2*K 3/(X 3)^3*mink U V

theorem affine_jet (X U : Vec) (i : Fin 4) :
    HasDerivAt (fun s=>line X U s i) (U i) 0 := by
  simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (U i)).const_add (X i))

theorem boost_jet (R : ℝ) (X U : Vec) (i : Fin 4) :
    HasDerivAt (fun s=>boost R (line X U s) i) (boostJet R X U i) 0 := by
  have D:=affine_jet X U
  have T:=D 0; have A:=D 1; have B:=D 2; have C:=D 3
  fin_cases i
  · apply (((T.fun_pow 2).const_sub (R^2) |>.fun_sub (((A.fun_pow 2).fun_add (B.fun_pow 2)).fun_add (C.fun_pow 2))).const_mul (π/R)).congr_deriv
    simp [boostJet,v4,line]; ring
  · apply (((T.const_mul (-2*π/R)).fun_mul A)).congr_deriv
    simp [boostJet,v4,line]; ring
  · apply (((T.const_mul (-2*π/R)).fun_mul B)).congr_deriv
    simp [boostJet,v4,line]; ring
  · apply (((T.const_mul (-2*π/R)).fun_mul C)).congr_deriv
    simp [boostJet,v4,line]; ring

theorem metric_jet {L : ℝ} {X : Vec} (Z : 0<X 3) (K U V : Vec) :
    HasDerivAt (fun s=>metric L (line X K s) U V) (metricJet L X K U V) 0 := by
  have D:=affine_jet X K 3
  have N : line X K 0 3≠0 := by simpa [line] using Z.ne'
  apply (((hasDerivAt_const (0:ℝ) (L^2)).fun_div (D.fun_pow 2) (pow_ne_zero _ N)).mul_const (mink U V)).congr_deriv
  unfold metricJet; simp [line]; field_simp [Z.ne'] <;> ring <;> simp

theorem actual_killing {R L : ℝ} {X : Vec} (Z : 0<X 3) (U V : Vec) :
    metricJet L X (boost R X) U V+metric L X (boostJet R X U) V+metric L X U (boostJet R X V)=0 := by
  unfold metricJet metric mink boost boostJet v4
  dsimp; field_simp [Z.ne'] <;> ring

theorem boost_norm (R L : ℝ) (X : Vec) :
    metric L X (boost R X) (boost R X)=
      -(π/R)^2*(L^2/(X 3)^2)*((R^2-(X 0)^2-radiusSq X)^2-4*(X 0)^2*radiusSq X) := by
  unfold metric mink boost v4 radiusSq; dsimp; ring

theorem center_time (R x y z : ℝ) :
    boost R (v4 0 x y z)=v4 (π/R*(R^2-x^2-y^2-z^2)) 0 0 0 := by
  ext i; fin_cases i <;> simp [boost,v4,radiusSq] <;> ring <;> simp

def futureNormal (L z : ℝ) := v4 (z/L) 0 0 0
def outwardNormal (R L x y z : ℝ) := v4 0 (z*x/(L*R)) (z*y/(L*R)) (z*z/(L*R))

theorem bifurcate {R x y z : ℝ} (F : x^2+y^2+z^2=R^2) : boost R (v4 0 x y z)=0 := by
  have E : R^2-x^2-y^2-z^2=0 := by linarith only [F]
  rw [center_time,E]; ext i; fin_cases i <;> simp [v4]

theorem unit_normals {R L x y z : ℝ} (rp : 0<R) (lp : 0<L) (zp : 0<z)
    (F : x^2+y^2+z^2=R^2) :
    metric L (v4 0 x y z) (futureNormal L z) (futureNormal L z)= -1 ∧
    metric L (v4 0 x y z) (outwardNormal R L x y z) (outwardNormal R L x y z)=1 ∧
    metric L (v4 0 x y z) (futureNormal L z) (outwardNormal R L x y z)=0 := by
  unfold metric mink futureNormal outwardNormal v4; dsimp
  constructor
  · field_simp [lp.ne',zp.ne'] <;> ring
  constructor
  · field_simp [lp.ne',zp.ne',rp.ne']; nlinarith only [F]
  · ring

theorem boost_temperature {R L x y z : ℝ} (rp : 0<R) (lp : 0<L) (F : x^2+y^2+z^2=R^2) :
    boostJet R (v4 0 x y z) (futureNormal L z)=(-2*π)•outwardNormal R L x y z ∧
    boostJet R (v4 0 x y z) (outwardNormal R L x y z)=(-2*π)•futureNormal L z := by
  constructor <;> ext i <;> fin_cases i <;> simp [boostJet,futureNormal,outwardNormal,v4] <;>
    field_simp [lp.ne',rp.ne'] <;> ring <;> linear_combination -z*F

#print axioms actual_killing
#print axioms boost_temperature
end AdS4CFT3.BulkDiskModular
