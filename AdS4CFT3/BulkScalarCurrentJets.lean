import AdS4CFT3.BulkDiskScalarStress
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The actual spacetime scalar current for the vacuum disk boost

Cartesian Poincaré coordinates (t,x,y,z), with x,y measured from any
chosen disk center. For a C² field, all first and second entries below
are evaluated Fréchet derivatives along coordinate lines. M=m²L² is
dimensionless, with no mass sign assumed. The current is densitized,
so its conservation is an ordinary four-coordinate divergence.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.ScalarModularCurrent
open BulkDiskModular

def basis (i : Fin 4) : Vec := fun j=>if i=j then 1 else 0
def sign (i : Fin 4) : ℝ := if i=0 then -1 else 1
def four (u : Fin 4→ℝ) := u 0+u 1+u 2+u 3
def grad (φ : Vec→ℝ) (X : Vec) : Vec := fun i=>fderiv ℝ φ X (basis i)
def hess (φ : Vec→ℝ) (X : Vec) (i j : Fin 4) := fderiv ℝ (fderiv ℝ φ) X (basis i) (basis j)

theorem line_zero (X U : Vec) : line X U 0=X := by funext i; simp [line]
theorem line_tangent (X U : Vec) : HasDerivAt (line X U) U 0 := hasDerivAt_pi.mpr (affine_jet X U)

theorem field_tangent {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (X : Vec) (i : Fin 4) :
    HasDerivAt (fun s=>φ (line X (basis i) s)) (grad φ X i) 0 :=
  (C.differentiable (by norm_num) X).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_tangent X (basis i)) (line_zero ..).symm

theorem grad_tangent {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (X : Vec) (i j : Fin 4) :
    HasDerivAt (fun s=>grad φ (line X (basis i) s) j) (hess φ X i j) 0 := by
  have G : ContDiff ℝ 1 (fderiv ℝ φ) := C.fderiv_right (by norm_num)
  have D:=(G.differentiable one_ne_zero X).hasFDerivAt.clm_apply (hasFDerivAt_const (basis j) X)
  have J:=D.comp_hasDerivAt_of_eq 0 (line_tangent X (basis i)) (line_zero ..).symm
  simpa [grad,hess,Function.comp_def] using J

theorem hess_symm {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (X : Vec) (i j : Fin 4) :
    hess φ X i j=hess φ X j i :=
  C.contDiffAt.isSymmSndFDerivAt (by simp) (basis i) (basis j)

def conformal (L : ℝ) (X : Vec) := L^2/(X 3)^2
def massLag (M f : ℝ) (X p : Vec) := (mink p p+M*f^2/(X 3)^2)/2
def current (L M R f : ℝ) (X p : Vec) (i : Fin 4) :=
  conformal L X*(boost R X i*massLag M f X p-sign i*p i*pairing p (boost R X))

/-- Minus the mixed stress tensor contracted with ξ, including √|g|. -/
theorem exact_stress (L M R f : ℝ) (X p : Vec) (i : Fin 4) (lp : 0<L) (zp : 0<X 3) :
    current L M R f X p i= -conformal L X*sign i*
      scalarStress L (M/L^2) f X p (basis i) (boost R X) := by
  fin_cases i <;> simp [current,scalarStress,metric,dualNorm,massLag,pairing,mink,sign,basis,conformal]
    <;> field_simp [lp.ne',zp.ne'] <;> ring <;> simp

theorem norm_jet {p : ℝ→Vec} (h : Vec) (D : ∀j,HasDerivAt (fun s=>p s j) (h j) 0) :
    HasDerivAt (fun s=>mink (p s) (p s)) (2*mink (p 0) h) 0 := by
  have u:=((D 0).neg.fun_mul (D 0)).fun_add ((D 1).fun_mul (D 1))
  apply ((u.fun_add ((D 2).fun_mul (D 2))).fun_add ((D 3).fun_mul (D 3))).congr_deriv
  simp only [mink,Pi.neg_apply]; ring

theorem pairing_jet {p k : ℝ→Vec} (h v : Vec) (D : ∀j,HasDerivAt (fun s=>p s j) (h j) 0)
    (F : ∀j,HasDerivAt (fun s=>k s j) (v j) 0) :
    HasDerivAt (fun s=>pairing (p s) (k s)) (pairing h (k 0)+pairing (p 0) v) 0 := by
  have u:=((D 0).fun_mul (F 0)).fun_add ((D 1).fun_mul (F 1))
  apply ((u.fun_add ((D 2).fun_mul (F 2))).fun_add ((D 3).fun_mul (F 3))).congr_deriv
  unfold pairing; ring

def lagJet (M f g : ℝ) (X U p h : Vec) :=
  mink p h+M*(f*g/(X 3)^2-f^2*U 3/(X 3)^3)
def conformalJet (L : ℝ) (X U : Vec) := -2*L^2*U 3/(X 3)^3
def currentJet (L M R f g : ℝ) (X U p h : Vec) (i : Fin 4) :=
  let k:=boost R X
  let v:=boostJet R X U
  conformalJet L X U*(k i*massLag M f X p-sign i*p i*pairing p k)+
  conformal L X*(v i*massLag M f X p+k i*lagJet M f g X U p h-
    sign i*(h i*pairing p k+p i*(pairing h k+pairing p v)))

theorem conformal_jet (L : ℝ) (X U : Vec) (Z : 0<X 3) :
    HasDerivAt (fun s=>conformal L (line X U s)) (conformalJet L X U) 0 := by
  have N : (line X U 0 3)^2≠0 := by rw [line_zero]; positivity
  apply ((hasDerivAt_const 0 (L^2)).fun_div ((affine_jet X U 3).fun_pow 2) N).congr_deriv
  rw [line_zero]; unfold conformalJet; field_simp [Z.ne'] <;> ring

theorem lag_jet (M : ℝ) (X U h : Vec) {f : ℝ→ℝ} {p : ℝ→Vec} {g : ℝ}
    (F : HasDerivAt f g 0) (P : ∀j,HasDerivAt (fun s=>p s j) (h j) 0) (Z : 0<X 3) :
    HasDerivAt (fun s=>massLag M (f s) (line X U s) (p s))
      (lagJet M (f 0) g X U (p 0) h) 0 := by
  have N : (line X U 0 3)^2≠0 := by rw [line_zero]; positivity
  have J:=((F.fun_pow 2).const_mul M).fun_div ((affine_jet X U 3).fun_pow 2) N
  apply (((norm_jet h P).fun_add J).div_const 2).congr_deriv
  rw [line_zero]; unfold lagJet; field_simp [Z.ne'] <;> ring

theorem current_jet {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec)
    (Z : 0<X 3) (i j : Fin 4) :
    HasDerivAt (fun s=>let Y:=line X (basis j) s; current L M R (φ Y) Y (grad φ Y) i)
      (currentJet L M R (φ X) (grad φ X j) X (basis j) (grad φ X) (hess φ X j) i) 0 := by
  let U:=basis j
  let f:=fun s=>φ (line X U s)
  let p:=fun s=>grad φ (line X U s)
  let k:=fun s=>boost R (line X U s)
  have F : HasDerivAt f (grad φ X j) 0 := field_tangent C X j
  have P : ∀a, HasDerivAt (fun s=>p s a) (hess φ X j a) 0 := grad_tangent C X j
  have K : ∀a, HasDerivAt (fun s=>k s a) (boostJet R X U a) 0 := boost_jet R X U
  have A:=(K i).fun_mul (lag_jet M X U (hess φ X j) F P Z)
  have B:=((P i).const_mul (sign i)).fun_mul (pairing_jet _ _ P K)
  apply ((conformal_jet L X U Z).fun_mul (A.fun_sub B)).congr_deriv
  simp only [k,p,f,line_zero,currentJet,U]; ring

#print axioms exact_stress
#print axioms current_jet
end AdS4CFT3.ScalarModularCurrent
