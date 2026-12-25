import AdS4CFT3.M2HiggsCollisionDifferential
import Mathlib.LinearAlgebra.Isomorphisms
/-! # The physical Poisson rank at any finite-rank Higgs configuration
The rank here is the dimension of invariant functions modulo the
radical of the evaluated Poisson form. It is *not* the dimension of
the Zariski tangent space of the quotient. Cluster multiplicities
enter the area form but never annihilate a complex symplectic plane. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def needle {u:configuration N}(p:Cluster u)(s:Bool)(q:Cluster u)(t:Bool):ℂ:=
  if q=p then if t=s then 1 else 0 else 0

theorem cluster_area_y (u:configuration N)(h:ℂ)(f:Cluster u→Bool→ℂ)(p:Cluster u):
    clusterForm u h f (needle p true)=h*((multiplicityAt u p:ℂ)*f p false):=by
  rw [clusterForm,Finset.sum_eq_single p]
  · simp [needle]
  · intro q _ ne;simp [needle,ne]
  · simp

theorem cluster_area_x (u:configuration N)(h:ℂ)(f:Cluster u→Bool→ℂ)(p:Cluster u):
    clusterForm u h f (needle p false)= -(h*((multiplicityAt u p:ℂ)*f p true)):=by
  rw [clusterForm,Finset.sum_eq_single p]
  · simp [needle]
  · intro q _ ne;simp [needle,ne]
  · simp

theorem full_cluster_nondegenerate (u:configuration N)(h:ℂ)(hn:h≠0)(f:Cluster u→Bool→ℂ):
    (∀g,clusterForm u h f g=0) ↔ f=0:=by
  constructor
  · intro eq;funext p s
    have pos:(multiplicityAt u p:ℂ)≠0:=by exact_mod_cast (multiplicity_positive u p).ne'
    cases s with
    | false=>
      have z:=eq (needle p true);rw [cluster_area_y] at z
      exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hn)).resolve_left pos
    | true=>
      have z:=eq (needle p false);rw [cluster_area_x,neg_eq_zero] at z
      exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hn)).resolve_left pos
  · rintro rfl g;simp [clusterForm]

def invisible (u:configuration N)(h:ℂ)(P:invariantRing N):Prop:=
  ∀Q:invariantRing N, MvPolynomial.eval u (braneBracket (C h) 0 P.val Q.val)=0

theorem physical_radical (u:configuration N)(h:ℂ)(hn:h≠0)(P:invariantRing N):
    invisible u h P ↔ P∈LinearMap.ker (clusterDifferential u):=by
  rw [LinearMap.mem_ker,←full_cluster_nondegenerate u h hn]
  constructor
  · intro hyp g;obtain ⟨Q,rfl⟩:=surjective_cluster_differential u g
    rw [←physical_cluster_form];exact hyp Q
  · intro hyp Q;rw [physical_cluster_form];exact hyp _

/-- The subspace is defined by the measurable Poisson pairing, not by
the cluster differential; its computed kernel is a theorem. -/
def fullNullSpace (u:configuration N)(h:ℂ)(hn:h≠0):Submodule ℂ (invariantRing N) where
  carrier:={P|invisible u h P}
  zero_mem':=(physical_radical u h hn 0).mpr (Submodule.zero_mem _)
  add_mem':=fun a b=>(physical_radical u h hn _).mpr
    (Submodule.add_mem _ ((physical_radical u h hn _).mp a) ((physical_radical u h hn _).mp b))
  smul_mem':=fun c _ a=>(physical_radical u h hn _).mpr
    (Submodule.smul_mem _ c ((physical_radical u h hn _).mp a))

theorem null_is_differential_kernel (u:configuration N)(h:ℂ)(hn:h≠0):
    fullNullSpace u h hn=LinearMap.ker (clusterDifferential u):=by
  ext P;exact physical_radical u h hn P

/-- The physical Poisson rank is 2 times the number of distinct brane
pairs. It includes full diagonal collisions and the empty configuration. -/
theorem physical_poisson_rank (u:configuration N)(h:ℂ)(hn:h≠0):
    Module.finrank ℂ ((invariantRing N) ⧸ fullNullSpace u h hn)=2*(occupied u).card:=by
  rw [null_is_differential_kernel]
  exact (LinearEquiv.finrank_eq ((clusterDifferential u).quotKerEquivOfSurjective
    (surjective_cluster_differential u))).trans (count_cluster_covectors u)

#print axioms physical_radical
#print axioms physical_poisson_rank
end AdS4CFT3.M2HiggsMixedTrace

