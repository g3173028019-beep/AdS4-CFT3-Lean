import AdS4CFT3.CP2OneForm
import AdS4CFT3.ProjectiveSectionL2
/-! Integration by parts on the *round S⁵* for horizontal projective
gradients and curls. Each complex ambient rotation is a linear
combination of actual infinitesimal real rotations that preserve the
round measure. This fixes the adjoints without assuming SU(3)
irreducibility or an inner product on a postulated mode space. -/
noncomputable section
namespace AdS4CFT3.CP2FormAdjoint
open CP2OneForm ProjectiveSphere ProjectiveSectionL2 ProjectiveRealForm MvPolynomial Complex SphereHilbertCasimir AngularCasimir
open scoped ComplexConjugate BigOperators
abbrev RP:=AmbientPolynomial 2
def coef (s b:Bool):ℂ:=if b then (if s then I else -I) else 1
def coord (s:Bool) (i:Fin 3):CP2OneForm.P:=if s then z i else w i
def der (s:Bool) (i:Fin 3):=if s then dw i else dz i
def O (s t:Bool) (i j:Fin 3) (f:CP2OneForm.P):CP2OneForm.P:=
 coord s i*der t j f-coord t j*der s i f
def rotSum (s t:Bool) (i j:Fin 3) (p:RP):RP:=
 ∑a:Bool,∑b:Bool,(coef s a*coef t b) • planeRotation (a,i) (b,j) p
theorem conjugate_coef (s b:Bool):conj (coef s b)=coef (!s) b:=by cases s <;> cases b <;> simp [coef]
theorem negative_adjoint (s t:Bool) (i j:Fin 3) (p q:RP):
 pair (rotSum s t i j p) q+pair p (rotSum (!s) (!t) i j q)=0:=by
 have h (a b:Bool):pair (planeRotation (a,i) (b,j) p) q= -pair p (planeRotation (a,i) (b,j) q):=by
  linear_combination skew_rotation (a,i) (b,j) p q
 simp only [pair] at h ⊢
 simp only [rotSum,map_sum,map_add,map_smul,sum_inner,inner_sum,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
  map_mul,conjugate_coef,h,Fintype.sum_bool];ring
theorem lift_z (i:Fin 3):mixedLift 2 (z i)=X (false,i)+C I*X (true,i):=by simp [mixedLift,holVar]
theorem lift_w (i:Fin 3):mixedLift 2 (w i)=X (false,i)-C I*X (true,i):=by simp [mixedLift,antiVar]
theorem realizes (s t:Bool) (i j:Fin 3) (f:CP2OneForm.P):
 rotSum s t i j (mixedLift 2 f)=(2:ℂ) • mixedLift 2 (O s t i j f):=by
 have I2:(C I:RP)^2= -1:=by rw [←map_pow,Complex.I_sq,map_neg,map_one]
 have I3:(C I:RP)^3= -C I:=by rw [pow_succ,I2];ring
 cases s <;> cases t <;>
  simp [rotSum,Fintype.sum_bool,coef,planeRotation,mixedLift_deriv_real,mixedLift_deriv_imag,
    MvPolynomial.smul_eq_C_mul,O,coord,der,lift_z,lift_w,map_ofNat] <;>
  ring_nf <;> simp [I2,I3] <;> ring
def Pinner (p q:CP2OneForm.P):ℂ:=inner ℂ (poly 2 p) (poly 2 q)
theorem toReal (p q:CP2OneForm.P):Pinner p q=pair (mixedLift 2 p) (mixedLift 2 q):=same_sphere_pair 2 p q
theorem ambient_adjoint (s t:Bool) (i j:Fin 3) (p q:CP2OneForm.P):
 Pinner (O s t i j p) q= -Pinner p (O (!s) (!t) i j q):=by
 have h:=negative_adjoint s t i j (mixedLift 2 p) (mixedLift 2 q)
 rw [realizes,realizes] at h
 simp only [toReal,pair] at *
 simp only [map_smul,inner_smul_left,inner_smul_right,map_ofNat] at h
 linear_combination h/2
/-- U(3) generators: multiplication of the holomorphic coordinate and
antiholomorphic lowering combine to give Lᵢⱼ†=Lⱼᵢ. -/
def L (i j:Fin 3) (f:CP2OneForm.P):CP2OneForm.P:=z i*dz j f-w j*dw i f
theorem Ladjoint (i j:Fin 3) (p q:CP2OneForm.P):Pinner (L i j p) q=Pinner p (L j i q):=by
 have h:=ambient_adjoint true false i j p q
 change Pinner (L i j p) q= -Pinner p (w i*dw j q-z j*dz i q) at h
 rw [show w i*dw j q-z j*dz i q= -L j i q by simp [L] <;> ring] at h
 simpa [Pinner] using h
end AdS4CFT3.CP2FormAdjoint
#print axioms AdS4CFT3.CP2FormAdjoint.ambient_adjoint
