import AdS4CFT3.D4FluxOrdinarySphereContinuousCore
import AdS4CFT3.D4FluxRaritaMonogenicPrimitive

/-! # Every polynomial spinor lies in the ordinary angular eigen core

The finite descending monogenic primitive from the preceding
checkpoint gives an induction on homogeneous degree. Subtract the
primitive of Df to leave a monogenic field; the primitive itself
is a finite combination of slash powers of strictly lower degree
fields. On the sphere slash becomes the normal Clifford, which
exchanges the positive and negative angular eigenfamilies. Thus
EVERY actual polynomial spinor lies in their span. The polynomial
approximation on the actual sphere then proves uniform density
of ordinary angular eigenfields, without assuming the round
Dirac eigenbasis from its tabulated eigenvalues. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinarySphereCoreDensity
open D4FluxOrdinarySphereContinuousCore
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaActualEulerHomogeneity (Ex actual_hom_iff actual_negative_zero)
open D4FluxRaritaMonogenicPrimitive
open D4FluxRaritaWeylCliffordAlgebra (D)
open D4FluxRaritaPolynomialGrades
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial

theorem primitive_mem (d r:ℕ) (f:F) (h:hom actual (d:ℂ) f)
    (H:∀j≤d,∀u:F,hom actual (j:ℂ) u→evF u∈core):
    evF (primitive actual d r f)∈core:=by
  induction d generalizing r f with
  | zero=>
    rw [primitive,map_smul]
    exact core.smul_mem _ (ev_powX f (r+1) (H 0 (by omega) f h))
  | succ d IH=>
    have HD:=hom_D h
    rw [show ((d+1:ℕ):ℂ)-1=(d:ℂ) by push_cast;ring] at HD
    have R:=IH (r+1) (D actual f) HD (fun j hj=>H j (by omega))
    have U:=ev_powX f (r+1) (H (d+1) (by omega) f h)
    rw [primitive,map_smul,map_sub,map_smul]
    exact core.smul_mem _ (core.sub_mem U (core.smul_mem _ R))
theorem homogeneous_mem (d:ℕ) (f:F) (h:hom actual (d:ℂ) f):evF f∈core:=by
  induction d using Nat.strong_induction_on generalizing f with
  | ind d IH=>
    cases d with
    | zero=>
      have hd:D actual f=0:=actual_negative_zero _ (by simpa using hom_D h)
      exact negative_mem 0 f ⟨h,hd⟩
    | succ d=>
      have HD:=hom_D h
      rw [show ((d+1:ℕ):ℂ)-1=(d:ℂ) by push_cast;ring] at HD
      let u:=primitive actual d 0 (D actual f)
      have hu:hom actual ((d+1:ℕ):ℂ) u:=by
        simpa using primitive_hom actual d 0 (D actual f) HD
      have Du:D actual u=D actual f:=primitive_D actual actual_negative_zero d 0 (D actual f) HD
      have R:evF u∈core:=primitive_mem d 0 _ HD (fun j hj v hv=>IH j (by omega) v hv)
      have U:evF (f-u)∈core:=negative_mem (d+1) _ ⟨hom_sub h hu,by rw [map_sub,Du,sub_self]⟩
      rw [show f=f-u+u by abel,map_add]
      exact core.add_mem U R

def packet (c:Bool) (b:Ket):P→ₗ[ℂ] F where
  toFun p k s:=if k=c ∧s=b then p else 0
  map_add' f g:=by funext k s;by_cases H:k=c ∧s=b <;>simp [H]
  map_smul' r f:=by funext k s;by_cases H:k=c ∧s=b <;>simp [H]
theorem monomial_hom (c:Bool) (b:Ket) (e:Ex) (r:ℂ):
    hom actual (e.degree:ℂ) (packet c b (monomial e r)):=by
  apply (actual_hom_iff _ _).mpr
  intro k s
  by_cases H:k=c ∧s=b
  · simp only [packet,LinearMap.coe_mk,AddHom.coe_mk,H,if_true]
    exact isHomogeneous_monomial _ rfl
  · simp [packet,H,isHomogeneous_zero]
theorem packet_mem (c:Bool) (b:Ket) (f:P):evF (packet c b f)∈core:=by
  induction f using MvPolynomial.induction_on' with
  | monomial e r=>exact homogeneous_mem e.degree _ (monomial_hom c b e r)
  | add p q hp hq=>rw [map_add,map_add];exact core.add_mem hp hq
theorem packet_sum (f:F):(∑c:Bool,∑b:Ket,packet c b (f c b))=f:=by
  funext k s
  simp only [packet,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,ite_and]
  simp
theorem polynomial_mem (f:F):evF f∈core:=by
  rw [←packet_sum f,map_sum]
  exact core.sum_mem fun c _=>by
    rw [map_sum]
    exact core.sum_mem fun b _=>packet_mem c b _
theorem uniform_dense:Dense (core:Set Fun):=by
  apply dense_evF.mono
  rintro _ ⟨f,rfl⟩
  exact polynomial_mem f
end AdS4CFT3.D4FluxOrdinarySphereCoreDensity
#print axioms AdS4CFT3.D4FluxOrdinarySphereCoreDensity.uniform_dense
