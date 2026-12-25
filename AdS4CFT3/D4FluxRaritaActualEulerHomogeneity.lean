import AdS4CFT3.D4FluxRaritaActualPolynomialOps
import AdS4CFT3.D4FluxRaritaPolynomialGrades
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Basic

/-! # The actual Euler eigenspaces are exactly homogeneous polynomial shells

This checks the coefficient action of Σ x_i∂_i, rather than treating
its eigenspaces as abstract infinite-dimensional modules. In the
actual eight-variable polynomial system, a nonzero coefficient on a
monomial of degree n forces the Euler eigenvalue to equal n. Thus
the physical integer homogeneous levels and the ordinary polynomial
shell dimensions are the correct domain for the rank calculation.
A negative Euler eigenvalue has zero eigenspace. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualEulerHomogeneity
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaWeylCliffordAlgebra (Axis Euler Euler_apply)
open D4FluxRaritaPolynomialGrades (hom)
open MvPolynomial
abbrev Ex:=Axis→₀ℕ
def scalarEuler (f:P):P:=∑i:Axis,X i*pderiv i f
theorem scalar_add (f g:P):scalarEuler (f+g)=scalarEuler f+scalarEuler g:=by
  simp [scalarEuler,map_add,mul_add,Finset.sum_add_distrib]
theorem scalar_monomial (m:Ex) (r:ℂ):
    scalarEuler (monomial m r)=(m.degree:ℂ) • monomial m r:=by
  simp only [scalarEuler,X_mul_pderiv_monomial,←Finset.sum_smul,←Finsupp.degree_eq_sum]
  rw [Nat.cast_smul_eq_nsmul]
theorem coeff_euler (f:P) (e:Ex):
    (scalarEuler f).coeff e=(e.degree:ℂ)*f.coeff e:=by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq=>rw [scalar_add,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add,mul_add]
  | monomial m r=>
    rw [scalar_monomial,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases h:e=m
    · subst e;rfl
    · simp [coeff_monomial,h,Ne.symm h]
theorem eigen_coeff (f:P) (z:ℂ) (H:scalarEuler f=z • f) (e:Ex) (he:f.coeff e≠0):
    (e.degree:ℂ)=z:=by
  have h:=congrArg (fun p:P=>p.coeff e) H
  change (scalarEuler f).coeff e=(z • f).coeff e at h
  rw [coeff_euler,MvPolynomial.coeff_smul,smul_eq_mul] at h
  exact mul_right_cancel₀ he h
theorem homogeneous_iff (f:P) (d:ℕ):scalarEuler f=(d:ℂ) • f ↔f.IsHomogeneous d:=by
  constructor
  · intro H e he
    change (Finsupp.weight (fun _ :Axis=>(1:ℕ))) e=d
    rw [←Finsupp.degree_eq_weight_one]
    exact_mod_cast eigen_coeff f (d:ℂ) H e he
  · intro H
    ext e
    rw [coeff_euler,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases h:f.coeff e=0
    · simp [h]
    · rw [show e.degree=d by rw [Finsupp.degree_eq_weight_one];exact H h]
theorem negative_zero (f:P) (H:scalarEuler f=(-1:ℂ) • f):f=0:=by
  ext e
  change f.coeff e=0
  by_contra h
  have E:=eigen_coeff f (-1:ℂ) H e h
  have R:=congrArg Complex.re E
  simp at R
  have hn:0≤(e.degree:ℝ):=Nat.cast_nonneg _
  linarith
theorem actual_euler (f:F) (c:Bool) (b:D4FluxEightCliffordChiralRealization.Ket):
    Euler actual f c b=scalarEuler (f c b):=by
  simp only [Euler_apply,Finset.sum_apply,actual,x_apply,dp_apply,scalarEuler]
theorem actual_hom_iff (f:F) (d:ℕ):
    hom actual (d:ℂ) f ↔∀c b,(f c b).IsHomogeneous d:=by
  constructor
  · intro H c b
    apply (homogeneous_iff _ _).mp
    have E:=congrFun (congrFun H c) b
    rw [actual_euler] at E
    exact E
  · intro H
    funext c b
    rw [actual_euler]
    exact (homogeneous_iff _ _).mpr (H c b)
theorem actual_negative_zero (f:F) (H:hom actual (-1:ℂ) f):f=0:=by
  funext c b
  have E:=congrFun (congrFun H c) b
  rw [actual_euler] at E
  exact negative_zero _ E
end AdS4CFT3.D4FluxRaritaActualEulerHomogeneity
#print axioms AdS4CFT3.D4FluxRaritaActualEulerHomogeneity.actual_hom_iff
