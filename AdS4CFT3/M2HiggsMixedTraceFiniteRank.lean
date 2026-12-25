import AdS4CFT3.M2HiggsMixedTraceFiltration
import AdS4CFT3.M2HiggsMixedTraceInvariant
/-! # Degree ≤N generators of the full k=1 symmetric-product Higgs ring
A trace of excess total degree is resolved by filling that many
distinct labels with degree-one x or y entries. Such a labeled orbit
is identically zero at rank N. Its nonzero factorial coefficient
solves for the single trace without collisions, denominators in
coordinates or generic-position assumptions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial

def boundedRing (N:ℕ):Subalgebra ℂ (Functions N):=
  Algebra.adjoin ℂ {F | ∃a:Weight,degree a≤N ∧ mixedTrace N a=F}
theorem small_generator (N:ℕ)(a:Weight)(ha:degree a≤N):mixedTrace N a∈boundedRing N:=
  Algebra.subset_adjoin ⟨a,ha,rfl⟩

def atoms (a:Weight):Fin (degree a)→Weight:=
  Fin.append (fun _:Fin a.1=>(1,0)) (fun _:Fin a.2=>(0,1))

theorem atoms_positive (a:Weight)(i:Fin (degree a)):0<degree (atoms a i):=by
  exact Fin.addCases (motive:=fun i=>0<degree (atoms a i))
    (fun j=>by simp [atoms,Fin.append_left,degree]) (fun j=>by simp [atoms,Fin.append_right,degree]) i

theorem atoms_total (a:Weight):total (atoms a)=a:=by
  rcases a with ⟨p,q⟩
  change (∑i:Fin (p+q),Fin.append (fun _:Fin p=>((1,0):Weight)) (fun _:Fin q=>((0,1):Weight)) i)=(p,q)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin]
  ext <;>simp [nsmul_eq_mul]

theorem atomic_rows (a:Weight)(m:ℕ)(ha:degree a=m+1):
    ∃w:Fin (m+1)→Weight,(∀i,0<degree (w i)) ∧ total w=a:=by
  let e:=finCongr ha.symm
  refine ⟨fun i=>atoms a (e i),fun i=>atoms_positive a _,?_⟩
  exact (Equiv.sum_comp e (atoms a)).trans (atoms_total a)

theorem finite_rank_generation (N:ℕ)(a:Weight):mixedTrace N a∈boundedRing N:=by
  suffices ∀d:ℕ,∀b:Weight,degree b=d→mixedTrace N b∈boundedRing N from this _ a rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih=>
    intro b bdeg
    by_cases small:d≤N
    · exact small_generator N b (by omega)
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    obtain ⟨w,pos,tot⟩:=atomic_rows b m bdeg
    have lower (v:Weight)(hv:degree v<degree (total w)):mixedTrace N v∈boundedRing N:=
      ih (degree v) (by rwa [tot,bdeg] at hv) v rfl
    have lead:=top_orbit_component (boundedRing N) m w pos lower
    rw [exclusion (by omega: N<m+1) w,tot,zero_sub] at lead
    have mulMem:C (topCoefficient m)*mixedTrace N b∈boundedRing N:=by
      simpa only [neg_neg] using (boundedRing N).neg_mem lead
    have solve:mixedTrace N b=C (topCoefficient m)⁻¹*(C (topCoefficient m)*mixedTrace N b):=by
      rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (top_nonzero m),map_one,one_mul]
    rw [solve];exact (boundedRing N).mul_mem ((boundedRing N).algebraMap_mem _) mulMem

/-- On the physical k=1 slice the honest mixed traces of total color
degree at most N generate its entire polynomial coordinate algebra.
This is generation, not freeness: mixed traces satisfy relations. -/
theorem finite_classical_higgs_generators (N:ℕ):boundedRing N=invariantRing N:=by
  rw [←entire_classical_higgs_ring]
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨a,_,rfl⟩;exact primitive_member _ _
  · apply Algebra.adjoin_le;rintro _ ⟨a,rfl⟩;exact finite_rank_generation _ _

#print axioms finite_rank_generation
#print axioms finite_classical_higgs_generators
end AdS4CFT3.M2HiggsMixedTrace

