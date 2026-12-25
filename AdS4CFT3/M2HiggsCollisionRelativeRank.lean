import AdS4CFT3.M2HiggsCollisionRelativeForm
/-! # Removing the two center Poisson directions from a collision stratum
A reference occupied brane pair is used only to coordinatize gradients
modulo translations. The resulting physical dimension and radical do
not depend on this choice. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
abbrev OtherCluster {u:configuration N}(b:Cluster u):={q:Cluster u//q≠b}

def slopeDifference (u:configuration N)(b:Cluster u):
    invariantRing N→ₗ[ℂ](OtherCluster b→Bool→ℂ) where
  toFun F q s:=clusterDifferential u F q.val s-clusterDifferential u F b s
  map_add' F G:=by
    funext q s
    change clusterDifferential u (F+G) q.val s-clusterDifferential u (F+G) b s=_
    rw [map_add];simp only [Pi.add_apply];ring
  map_smul' c F:=by
    funext q s
    change clusterDifferential u (c • F) q.val s-clusterDifferential u (c • F) b s=_
    rw [map_smul];simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem surjective_slope_difference (u:configuration N)(b:Cluster u):
    Function.Surjective (slopeDifference u b):=by
  intro g
  let f (q:Cluster u):Bool→ℂ:=if h:q=b then 0 else g ⟨q,h⟩
  obtain ⟨P,eq⟩:=surjective_cluster_differential u f
  use P;funext q s
  change clusterDifferential u P q.val s-clusterDifferential u P b s=g q s
  rw [eq];simp [f,q.property]

theorem vanishing_differences (u:configuration N)(b:Cluster u)(P:invariantRing N):
    P∈LinearMap.ker (slopeDifference u b) ↔ ∃a:Bool→ℂ,clusterDifferential u P=fun _=>a:=by
  rw [LinearMap.mem_ker];constructor
  · intro z;use clusterDifferential u P b
    funext q s
    by_cases eq:q=b
    · subst q;rfl
    · exact sub_eq_zero.mp (congrFun (congrFun z ⟨q,eq⟩) s)
  · rintro ⟨a,eq⟩;funext q s
    change clusterDifferential u P q.val s-clusterDifferential u P b s=0
    rw [eq,sub_self]

theorem relative_kernel_at [NeZero N](u:configuration N)(b:Cluster u)(h:ℂ)(hn:h≠0)(P:invariantRing N):
    relativeInvisible u h P ↔ P∈LinearMap.ker (slopeDifference u b):=
  (relative_radical_is_translation u h hn P).trans (vanishing_differences u b P).symm

def baseCluster [NeZero N](u:configuration N):Cluster u:=
  cluster u ⟨0,Nat.pos_of_ne_zero (NeZero.ne N)⟩

def relativeNullSpace [NeZero N](u:configuration N)(h:ℂ)(hn:h≠0):Submodule ℂ (invariantRing N) where
  carrier:={P|relativeInvisible u h P}
  zero_mem':=(relative_kernel_at u (baseCluster u) h hn 0).mpr (Submodule.zero_mem _)
  add_mem':=fun a b=>(relative_kernel_at u (baseCluster u) h hn _).mpr
    (Submodule.add_mem _ ((relative_kernel_at u (baseCluster u) h hn _).mp a)
      ((relative_kernel_at u (baseCluster u) h hn _).mp b))
  smul_mem':=fun c _ a=>(relative_kernel_at u (baseCluster u) h hn _).mpr
    (Submodule.smul_mem _ c ((relative_kernel_at u (baseCluster u) h hn _).mp a))

theorem relative_null_is_kernel [NeZero N](u:configuration N)(h:ℂ)(hn:h≠0)(b:Cluster u):
    relativeNullSpace u h hn=LinearMap.ker (slopeDifference u b):=by
  ext F;exact relative_kernel_at u b h hn F

theorem relative_covector_dimension (u:configuration N)(b:Cluster u):
    Module.finrank ℂ (OtherCluster b→Bool→ℂ)=2*((occupied u).card-1):=by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi,OtherCluster,Fintype.card_subtype_compl,mul_comm]

/-- This uses δ_ij−1/N on the entire paired invariant polynomial algebra.
The two barycenter directions drop out, including at all coincident
configurations. No smoothness assumption on the quotient is needed. -/
theorem physical_projected_rank [NeZero N](u:configuration N)(h:ℂ)(hn:h≠0):
    Module.finrank ℂ ((invariantRing N) ⧸ relativeNullSpace u h hn)=2*((occupied u).card-1):=by
  rw [relative_null_is_kernel u h hn (baseCluster u)]
  exact (LinearEquiv.finrank_eq ((slopeDifference u (baseCluster u)).quotKerEquivOfSurjective
    (surjective_slope_difference u (baseCluster u)))).trans (relative_covector_dimension u _)

#print axioms relative_kernel_at
#print axioms physical_projected_rank
end AdS4CFT3.M2HiggsMixedTrace

