import AdS4CFT3.D4FluxAmbientDualRadialOscillator

/-! # Exact orbital Casimir of each ambient polynomial component

For the actual Cartesian rotation generator K_ij=x_i∂_j−x_j∂_i,
one half the sum of the squares is
r²Δ−Euler²−6Euler in eight dimensions. This is the scalar
component angular Casimir, independent of exterior form grade.
It supplies the eigenvalue −n(n+6) on the entire homogeneous
harmonic layer. The subsequent Haar Green identity thus
orthogonalizes different polynomial degrees without any
assumed angular spectrum. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientScalarOrbitalCasimir
open D4FluxAmbientFormOscillator D4FluxAmbientDualRadialOscillator
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def orbital (i j:Axis):End V:=(A.x i).comp (A.p j)-(A.x j).comp (A.p i)
theorem orbital_apply (i j:Axis) (T:V):orbital A i j T=A.x i (A.p j T)-A.x j (A.p i T):=rfl

theorem orbital_square (i j:Axis) (T:V):
    orbital A i j (orbital A i j T)=
      A.x i (A.x i (A.p j (A.p j T)))+A.x j (A.x j (A.p i (A.p i T)))-
      (2:ℂ) • A.x i (A.x j (A.p i (A.p j T)))+
      (if i=j then (2:ℂ) • A.x i (A.p i T) else 0)-
      A.x i (A.p i T)-A.x j (A.p j T):=by
  by_cases h:i=j
  · subst j
    simp [orbital_apply,two_smul]
  · simp [orbital_apply,A.px,h,Ne.symm h,map_add,map_sub]
    simp only [A.pp j i,A.xx j i]
    rw [two_smul]
    abel

def mixedSecond (T:V):V:=∑i:Axis,∑j:Axis,A.x i (A.x j (A.p i (A.p j T)))
theorem euler_square (T:V):euler A (euler A T)=euler A T+mixedSecond A T:=by
  simp only [euler,compose_apply,map_sum,A.px,map_add,Finset.sum_add_distrib,mixedSecond]
  have E:(∑j:Axis,∑i:Axis,A.x i (if i=j then A.p j T else 0))=∑i:Axis,A.x i (A.p i T):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  rw [E]
  congr 1
  exact Finset.sum_comm
theorem summed_first (T:V):
    (∑i:Axis,∑j:Axis,A.x i (A.x i (A.p j (A.p j T))))=radiusSquare A (lap A T):=by
  simp only [radiusSquare,lap,compose_apply,map_sum]
  exact Finset.sum_comm
theorem summed_second (T:V):
    (∑i:Axis,∑j:Axis,A.x j (A.x j (A.p i (A.p i T))))=radiusSquare A (lap A T):=by
  rw [Finset.sum_comm,summed_first]
theorem summed_diag (T:V):
    (∑i:Axis,∑j:Axis,if i=j then (2:ℂ) • A.x i (A.p i T) else 0)=
      (2:ℂ) • euler A T:=by
  simp only [euler,compose_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp
theorem summed_euler_i (T:V):
    (∑i:Axis,∑j:Axis,A.x i (A.p i T))=(8:ℂ) • euler A T:=by
  simp only [Finset.sum_const,Fintype.card_fin,euler,compose_apply,←Finset.smul_sum]
  exact (Nat.cast_smul_eq_nsmul (R:=ℂ) 8 _).symm
theorem summed_euler_j (T:V):
    (∑i:Axis,∑j:Axis,A.x j (A.p j T))=(8:ℂ) • euler A T:=by
  rw [Finset.sum_comm,summed_euler_i]

def casimir :End V:=(1/2:ℂ) • ∑i:Axis,∑j:Axis,(orbital A i j).comp (orbital A i j)
theorem casimir_identity (T:V):casimir A T=
    radiusSquare A (lap A T)-euler A (euler A T)-(6:ℂ) • euler A T:=by
  simp only [casimir,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,orbital_square,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,
    summed_first,summed_second,summed_diag,summed_euler_i,summed_euler_j]
  rw [←show mixedSecond A T=∑i:Axis,∑j:Axis,A.x i (A.x j (A.p i (A.p j T))) from rfl]
  rw [euler_square]
  module
theorem harmonic_eigen {n:ℂ} {T:V} (he:euler A T=n • T) (hl:lap A T=0):
    casimir A T= -(n*(n+6)) • T:=by
  rw [casimir_identity,hl,map_zero,zero_sub,he,map_smul,he,smul_smul]
  module
end D4FluxAmbientScalarOrbitalCasimir
#print axioms AdS4CFT3.D4FluxAmbientScalarOrbitalCasimir.casimir_identity
#print axioms AdS4CFT3.D4FluxAmbientScalarOrbitalCasimir.harmonic_eigen
