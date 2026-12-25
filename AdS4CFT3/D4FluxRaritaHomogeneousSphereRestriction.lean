import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity
import AdS4CFT3.D4FluxAmbientSphereCliffordSplit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Sqrt

/-! # No loss of any homogeneous coefficient on the real round sphere

Restriction of a homogeneous polynomial to the unit real sphere is
injective, not only at degree one. Every real vector is a scalar
multiple of a unit real normal, even the zero vector (using scale 0).
Homogeneity extends a value identity on that sphere to all real
points; polynomial function extensionality on the product of the
infinite real subsets of C then gives equality of the actual complex
polynomials. This guards the rank-nullity calculation against a
possible restriction kernel at higher degrees. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction
open D4FluxRaritaActualPolynomialOps (P F value)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaPolynomialGrades (hom)
open MvPolynomial

abbrev RealVec:=Axis→ℝ
def unit (n:RealVec):Prop:=(∑i,n i^2)=1
abbrev Sphere:={n:RealVec // unit n}
def axis (j:Axis):Sphere:=⟨fun i=>if i=j then 1 else 0,by
  change (∑i:Axis,(if i=j then (1:ℝ) else 0)^2)=1
  simp [ite_pow,Finset.sum_ite_eq']⟩
def complexify (n:RealVec):Axis→ℂ:=fun i=>n i
theorem complex_unit (n:Sphere):
    D4FluxAmbientSphereCliffordSplit.unit (complexify n.1):=by
  have H:(∑i,n.1 i^2)=1:=n.2
  change (∑i:Axis,(n.1 i:ℂ)^2)=1
  exact_mod_cast H
theorem radial (x:RealVec):∃(r:ℝ)(n:Sphere),x=r • n.1:=by
  by_cases H:x=0
  · exact ⟨0,axis 0,by simp [H]⟩
  · let s:ℝ:=∑i,x i^2
    have hsn:0≤s:=Finset.sum_nonneg (fun i _=>sq_nonneg (x i))
    have hs:0<s:=by
      by_contra hn
      have E:s=0:=by linarith
      have eq:=Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun i:Axis=>x i^2) (fun i _=>sq_nonneg (x i))
      apply H
      funext i
      have z:=eq.mp E i (Finset.mem_univ _)
      have zz:x i*x i=0:=by simpa [pow_two] using z
      exact (mul_eq_zero.mp zz).elim id id
    let r:=Real.sqrt s
    have hr:0<r:=Real.sqrt_pos.2 hs
    let y:RealVec:=fun i=>x i/r
    have hy:unit y:=by
      change (∑i,(x i/r)^2)=1
      simp only [div_pow,←Finset.sum_div]
      change s/r^2=1
      rw [Real.sq_sqrt hsn,div_self (ne_of_gt hs)]
    refine ⟨r,⟨y,hy⟩,?_⟩
    funext i
    change x i=r*(x i/r)
    field_simp
theorem complex_scale (r:ℝ) (n:RealVec):
    complexify (r • n)=(r:ℂ) • complexify n:=by
  funext i;simp [complexify,smul_eq_mul]
theorem eval_injective {d:ℕ} {p q:P} (hp:p.IsHomogeneous d) (hq:q.IsHomogeneous d)
    (H:∀n:Sphere,eval (complexify n.1) p=eval (complexify n.1) q):p=q:=by
  apply MvPolynomial.funext_set (fun _:Axis=>Set.range ((↑):ℝ→ℂ))
    (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  have ex (i:Axis):∃r:ℝ,(r:ℂ)=x i:=hx i (Set.mem_univ _)
  choose y hy using ex
  have qx:complexify y=x:=funext hy
  obtain ⟨r,n,h⟩:=radial y
  rw [←qx,h,complex_scale,hp.eval_smul,hq.eval_smul,H]
theorem field_injective (d:ℕ) {f g:F} (hf:hom actual (d:ℂ) f)
    (hg:hom actual (d:ℂ) g) (H:∀n:Sphere,value (complexify n.1) f=value (complexify n.1) g):
    f=g:=by
  funext c b
  apply eval_injective ((actual_hom_iff _ _).mp hf c b) ((actual_hom_iff _ _).mp hg c b)
  intro n
  exact congrFun (congrFun (H n) c) b
end AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction
#print axioms AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction.field_injective
