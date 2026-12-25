import AdS4CFT3.D4GoldstinoBundle
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Trace
/-! The graded Goldstino character on the actual exterior powers (not a
count from six independent formal symbols). The GL₃ determinant weight
is retained on every level rather than discarded as an SU₃ singlet:
it is nontrivial over the dual projective moduli space. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoCharacter
open Module exteriorPower D4GoldstinoBundle
abbrev V:=Fin 6→ℂ
abbrev basis6:=Pi.basisFun ℂ (Fin 6)
def diag (w:Fin 6→ℂ):V→ₗ[ℂ]V:=basis6.constr ℂ (fun i=>w i • basis6 i)
theorem column (w:Fin 6→ℂ) (i:Fin 6):diag w (basis6 i)=w i • basis6 i:=by simp [diag]
theorem eigen (w:Fin 6→ℂ) (r:ℕ) (S:Set.powersetCard (Fin 6) r):
 map r (diag w) ((basis6.exteriorPower r) S)=(∏ i∈S.val,w i) • (basis6.exteriorPower r) S:=by
 classical
 let h:=Set.powersetCard.ofFinEmbEquiv.symm S
 rw [basis_apply,ιMulti_family,map_apply_ιMulti]
 change ιMulti ℂ r (fun j=>diag w (basis6 (h j)))=_ • ιMulti ℂ r (fun j=>basis6 (h j))
 simp only [column,AlternatingMap.map_smul_univ]
 congr 1
 change (∏i,w (S.val.orderEmbOfFin S.property i))=_
 conv_rhs=>rw [←Finset.image_orderEmbOfFin_univ S.val S.property,Finset.prod_image (fun a _ b _ h=>(S.val.orderEmbOfFin S.property).injective h)]
theorem exterior_trace (w:Fin 6→ℂ) (r:ℕ):
 LinearMap.trace ℂ _ (map r (diag w))=∑S:Set.powersetCard (Fin 6) r,∏i∈S.val,w i:=by
 classical
 rw [LinearMap.trace_eq_matrix_trace ℂ (basis6.exteriorPower r)]
 apply Finset.sum_congr rfl;intro S hS
 simp only [Matrix.diag,LinearMap.toMatrix_apply]
 rw [eigen];simp only [map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
def weight (s v x y z:ℂ):Fin 6→ℂ:=![s*x,s*y,s*z,v*x,v*y,v*z]
def generating (t:ℂ) (w:Fin 6→ℂ):ℂ:=∑S:Finset (Fin 6),t^S.card*∏i∈S,w i
theorem product (t:ℂ) (w:Fin 6→ℂ):generating t w=∏i:Fin 6,(1+t*w i):=by
 classical
 rw [Finset.prod_one_add]
 simp [generating,Finset.powerset_univ,Finset.prod_mul_distrib]
/-- Coordinates u,v,w are the fundamental tangent hyperplane weights;
the Goldstino internal weights are their pair products, not u,v,w. -/
theorem internal (u:Fin 3→ℂ):
 bivChange (Matrix.diagonal u)=Matrix.diagonal (fun i=>u (i+1)*u (i+2)):=by
 ext i j;rw [biv_entry];fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
def coeffs (s v a b c:ℂ):Fin 7→ℂ:=![
 1,(s+v)*a,
 (s^2+1+v^2)*b+(a^2-b),
 (s^3+s+v+v^3)*c+(s+v)*(a*b-c),
 (s^2+1+v^2)*(a*c)+(b^2-a*c),
 (s+v)*(b*c),c^2]
theorem multiplet (t s x y z:ℂ) (hs:s≠0):
 generating t (weight s s⁻¹ x y z)=
 ∑r:Fin 7,t^r.val*coeffs s s⁻¹ (x+y+z) (x*y+y*z+z*x) (x*y*z) r:=by
 rw [product]
 have P (q:ℂ):(1+t*q*x)*(1+t*q*y)*(1+t*q*z)=
   1+t*q*(x+y+z)+(t*q)^2*(x*y+y*z+z*x)+(t*q)^3*(x*y*z):=by ring
 have F (a b c:ℂ):
  (1+t*s*a+(t*s)^2*b+(t*s)^3*c)*(1+t*s⁻¹*a+(t*s⁻¹)^2*b+(t*s⁻¹)^3*c)=
  ∑r:Fin 7,t^r.val*coeffs s s⁻¹ a b c r:=by
  simp [Fin.sum_univ_succ,coeffs]
  field_simp [hs] <;> ring
 rw [←F,←P,←P]
 simp [weight,Fin.prod_univ_succ] <;> ring
theorem dimensions (r:ℕ):Module.finrank ℂ (⋀[ℂ]^r V)=Nat.choose 6 r:=by simp
theorem degrees : (fun r:Fin 7=>Nat.choose 6 r.val)=![1,6,15,20,15,6,1]:=by decide
end AdS4CFT3.D4GoldstinoCharacter
#print axioms AdS4CFT3.D4GoldstinoCharacter.exterior_trace
#print axioms AdS4CFT3.D4GoldstinoCharacter.multiplet
