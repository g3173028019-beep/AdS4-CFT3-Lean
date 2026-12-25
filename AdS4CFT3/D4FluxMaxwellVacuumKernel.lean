import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Position-space electric AdS₄ Maxwell kernel and separated current response

In the upper Poincaré half-space 0 is the holographic coordinate and
j=1,2,3 the source polarization. Maxwell theory in four dimensions is
conformally invariant: √g g^{MA}g^{NB} is the flat density. Use the usual
inversion tensor A_{Mj}=c z(δ_{Mj}/s²−2X_MX_j/s³), s=z²+|x|².
Differentiate the actual potential in all four coordinate directions.
The normal electric field has a nonzero separated boundary limit even
though A_z itself vanishes there. The continuation to z=0 below is only
used away from x=0; delta/contact terms and magnetic quantization are
not part of the statement. -/
noncomputable section
namespace AdS4CFT3.D4FluxMaxwellVacuumKernel
abbrev Axis:=Fin 4
abbrev Polar:=Fin 3
abbrev Point:=Axis→ℝ
def e (a b:Axis):ℝ:=if a=b then 1 else 0
theorem e_symm (a b:Axis):e a b=e b a:=by simp [e,eq_comm]
def shift (X:Point) (a:Axis) (t:ℝ):Point:=fun i=>X i+t*e a i
def s (X:Point):ℝ:=∑i:Axis,(X i)^2
theorem coordinate (X:Point) (a i:Axis):HasDerivAt (fun t=>shift X a t i) (e a i) 0:=by
  convert ((hasDerivAt_id' (0:ℝ)).mul_const (e a i)).const_add (X i) using 1 <;>simp [shift]
theorem s_shift (X:Point) (a:Axis) (t:ℝ):s (shift X a t)=s X+2*X a*t+t^2:=by
  fin_cases a <;>simp [s,shift,e,Fin.sum_univ_four] <;>ring
theorem radius_d (X:Point) (a:Axis):HasDerivAt (fun t=>s (shift X a t)) (2*X a) 0:=by
  simp only [s_shift]
  convert (((hasDerivAt_id' (0:ℝ)).const_mul (2*X a)).const_add (s X)).add
    (hasDerivAt_pow 2 (0:ℝ)) using 1 <;>simp
def potential (c:ℝ) (X:Point) (m:Axis) (j:Polar):ℝ:=
  c*(X 0*e m j.succ/(s X)^2-2*X 0*X m*X j.succ/(s X)^3)
def dA (c:ℝ) (X:Point) (a m:Axis) (j:Polar):ℝ:=
  c*(e a 0*e m j.succ/(s X)^2-4*X 0*X a*e m j.succ/(s X)^3
    -2*(e a 0*X m*X j.succ+X 0*e a m*X j.succ+X 0*X m*e a j.succ)/(s X)^3
    +12*X 0*X a*X m*X j.succ/(s X)^4)
theorem covariant_d (c:ℝ) (X:Point) (a m:Axis) (j:Polar) (P:s X≠0):
    HasDerivAt (fun t=>potential c (shift X a t) m j) (dA c X a m j) 0 := by
  have R:=radius_d X a
  have point:shift X a 0=X:=by funext i;simp [shift]
  have N:s (shift X a 0)≠0:=point.symm ▸ P
  have u:=((coordinate X a 0).mul_const (e m j.succ)).div (R.pow 2) (pow_ne_zero _ N)
  have v:=((((coordinate X a 0).const_mul 2).mul (coordinate X a m)).mul (coordinate X a j.succ)).div
    (R.pow 3) (pow_ne_zero _ N)
  convert (u.sub v).const_mul c using 1
  · funext t;rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,point,dA];field_simp [P];ring
def radialNormal (m:Axis):ℝ:=e m 0
def U (m n:Axis) (j:Polar):ℝ:=radialNormal m*e n j.succ-radialNormal n*e m j.succ
def V (X:Point) (m n:Axis) (j:Polar):ℝ:=
  X 0*(X m*e n j.succ-X n*e m j.succ)+(radialNormal m*X n-radialNormal n*X m)*X j.succ
def electric (c:ℝ) (X:Point) (m n:Axis) (j:Polar):ℝ:=
  c*(U m n j/(s X)^2-2*V X m n j/(s X)^3)
theorem field_strength (c:ℝ) (X:Point) (m n:Axis) (j:Polar) (P:s X≠0):
    deriv (fun t=>potential c (shift X m t) n j) 0-
    deriv (fun t=>potential c (shift X n t) m j) 0=electric c X m n j:=by
  rw [(covariant_d c X m n j P).deriv,(covariant_d c X n m j P).deriv]
  unfold dA electric U V radialNormal;rw [e_symm n m];ring
/-- Tangential projector in the CFT current two-point function, not the
transverse momentum-space projection. -/
def inversion (X:Point) (i j:Polar):ℝ:=e i.succ j.succ-2*X i.succ*X j.succ/s X
theorem at_boundary (c:ℝ) (X:Point) (B:X 0=0) (i j:Polar):
    electric c X 0 i.succ j=c*inversion X i j/(s X)^2 := by
  simp only [electric,U,V,radialNormal,B,e,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),if_false,if_true,
    zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_add,inversion]
  ring
theorem actual_normal (c:ℝ) (X:Point) (B:X 0=0) (P:s X≠0) (i j:Polar):
    deriv (fun t=>potential c (shift X 0 t) i.succ j) 0-
    deriv (fun t=>potential c (shift X i.succ t) 0 j) 0=c*inversion X i j/(s X)^2 :=by
  rw [field_strength c X _ _ j P,at_boundary c X B]
end AdS4CFT3.D4FluxMaxwellVacuumKernel
#print axioms AdS4CFT3.D4FluxMaxwellVacuumKernel.actual_normal
