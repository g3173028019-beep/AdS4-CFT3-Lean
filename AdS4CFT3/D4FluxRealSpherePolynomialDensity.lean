import AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Actual real-ambient S⁷ polynomial approximation

Use the very same real unit-normal subtype on which the new
Rarita polynomial fields were evaluated. It is compact as a closed
subset of the coordinate cube [-1,1]^8. Its scalar complex polynomial
algebra is closed under conjugation because all eight coordinate
functions are real, and separates different sphere points.
Stone-Weierstrass therefore gives uniform approximation in the
actual sphere topology, not in a completion of a stipulated
polynomial space. -/
noncomputable section
namespace AdS4CFT3.D4FluxRealSpherePolynomialDensity
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (RealVec Sphere unit complexify)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial

theorem unit_closed:IsClosed {x:RealVec | unit x}:=by
  change IsClosed {x:RealVec | (∑i:Axis,x i^2)=1}
  exact isClosed_eq (by fun_prop) continuous_const
theorem unit_cube:{x:RealVec | unit x}⊆Set.pi Set.univ (fun _=>Set.Icc (-1:ℝ) 1):=by
  intro x H i _
  have he:(∑j:Axis,x j^2)=1:=H
  have hl:x i^2≤∑j:Axis,x j^2:=Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ _)
  rw [he] at hl
  exact ⟨by nlinarith,by nlinarith⟩
theorem unit_compact:IsCompact {x:RealVec | unit x}:=by
  apply (isCompact_pi_infinite (fun _ :Axis=>isCompact_Icc (a:=(-1:ℝ)) (b:=1))).of_isClosed_subset
  · exact unit_closed
  · simpa [Set.pi] using unit_cube
instance :CompactSpace Sphere:=isCompact_iff_compactSpace.mp unit_compact

def coord (i:Axis):C(Sphere,ℂ):=
  ⟨fun n=>complexify n.1 i,Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal)⟩
def evalPoly:P→ₐ[ℂ] C(Sphere,ℂ):=aeval coord
theorem eval_apply (f:P) (n:Sphere):evalPoly f n=eval (complexify n.1) f:=by
  let E:=ContinuousMap.evalAlgHom ℂ ℂ n
  change E ((aeval coord) f)=_
  rw [comp_aeval_apply]
  rfl
theorem star_coord (i:Axis):star (coord i)=coord i:=by
  ext n;change star ((n.1 i:ℝ):ℂ)=((n.1 i:ℝ):ℂ);simp
theorem star_poly (f:P):star (evalPoly f)∈evalPoly.range:=by
  induction f using MvPolynomial.induction_on with
  | C r=>exact ⟨C (star r),by ext n;simp [eval_apply]⟩
  | add f h hf hh=>rw [map_add,star_add];exact evalPoly.range.add_mem hf hh
  | mul_X f i hf=>
    rw [map_mul,star_mul]
    apply evalPoly.range.mul_mem _ hf
    refine ⟨X i,?_⟩
    change evalPoly (X i)=star (evalPoly (X i))
    rw [show evalPoly (X i)=coord i by exact aeval_X coord i,star_coord]
def algebra:StarSubalgebra ℂ C(Sphere,ℂ) where
  toSubalgebra:=evalPoly.range
  star_mem':=by rintro f ⟨p,rfl⟩;exact star_poly p
theorem separates:algebra.SeparatesPoints:=by
  intro x y H
  have E:∃i:Axis,x.1 i≠y.1 i:=by
    by_contra! h;exact H (Subtype.ext (funext h))
  obtain ⟨i,hi⟩:=E
  refine ⟨_,⟨coord i,⟨X i,aeval_X coord i⟩,rfl⟩,?_⟩
  exact fun h=>hi (Complex.ofReal_injective h)
theorem dense_eval:DenseRange evalPoly:=by
  rw [DenseRange,dense_iff_closure_eq]
  change closure (algebra:Set C(Sphere,ℂ))=Set.univ
  rw [←StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates]
  rfl
end AdS4CFT3.D4FluxRealSpherePolynomialDensity
#print axioms AdS4CFT3.D4FluxRealSpherePolynomialDensity.dense_eval
