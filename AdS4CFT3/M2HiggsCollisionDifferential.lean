import AdS4CFT3.M2HiggsCollisionJets
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Exact differential image at finite-rank Higgs collision loci
When two branes coincide, their transposition fixes the configuration.
Weyl invariance forces all invariant gradients on those labels to
agree. Explicit polynomial jets realize all assignments independently
on distinct clusters. This describes the Hamiltonian covectors, not
the usually larger Zariski tangent space of a singular quotient. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def representative (u:configuration N)(p:Cluster u):Fin N:=(Finset.mem_image.mp p.property).choose
theorem representative_is (u:configuration N)(p:Cluster u):cluster u (representative u p)=p:=by
  apply Subtype.ext;exact (Finset.mem_image.mp p.property).choose_spec.2

theorem swap_fixes (u:configuration N)(i j:Fin N)(same:atom u i=atom u j):
    permute (Equiv.swap i j) u=u:=by
  funext c;obtain ⟨k,s⟩:=c
  have values:=congrFun same (0,s)
  change u (i,s)=u (j,s) at values
  change u (Equiv.swap i j k,s)=u (k,s)
  by_cases a:k=i
  · subst k;rw [Equiv.swap_apply_left];exact values.symm
  · by_cases b:k=j
    · subst k;rw [Equiv.swap_apply_right];exact values
    · rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem forced_equal_jets (u:configuration N)(P:invariantRing N)(i j:Fin N)(same:cluster u i=cluster u j)(s:Bool):
    jet u P.val i s=jet u P.val j s:=by
  let g:=Equiv.swap i j
  have fix:permute g u=u:=swap_fixes u i j (congrArg Subtype.val same)
  have inv:action g P.val=P.val:=P.property g
  calc
    jet u P.val i s=MvPolynomial.eval (permute g u) (pderiv (i,s) P.val):=by rw [fix];rfl
    _=MvPolynomial.eval u (action g (pderiv (i,s) P.val)):=(action_at _ _ _).symm
    _=jet u P.val j s:=by rw [←relabel_derivative,inv];simp [g,jet]

def clusterCovectors (u:configuration N):=Cluster u→Bool→ℂ

def clusterDifferential (u:configuration N):invariantRing N→ₗ[ℂ](Cluster u→Bool→ℂ):=
  LinearMap.pi (fun p=>LinearMap.pi (fun s=>(MvPolynomial.aeval u).toLinearMap.comp
    ((pderiv (representative u p,s)).toLinearMap.comp (invariantRing N).val.toLinearMap)))

theorem differential_at (u:configuration N)(P:invariantRing N)(i:Fin N)(s:Bool):
    clusterDifferential u P (cluster u i) s=jet u P.val i s:=
  forced_equal_jets u P _ _ (representative_is u (cluster u i)) s

theorem surjective_cluster_differential (u:configuration N):Function.Surjective (clusterDifferential u):=by
  intro f;refine ⟨realizeJet u f,?_⟩
  funext p s
  change jet u (realizeJet u f).val (representative u p) s=f p s
  rw [all_cluster_jets_realized,representative_is]

theorem count_cluster_covectors (u:configuration N):
    Module.finrank ℂ (Cluster u→Bool→ℂ)=2*(occupied u).card:=by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi,mul_comm]

def multiplicityAt (u:configuration N)(p:Cluster u):ℕ:=
  (univ.filter (fun i:Fin N=>cluster u i=p)).card
theorem multiplicity_positive (u:configuration N)(p:Cluster u):0<multiplicityAt u p:=
  Finset.card_pos.mpr ⟨representative u p,Finset.mem_filter.mpr ⟨mem_univ _,representative_is u p⟩⟩

theorem group_by_clusters (u:configuration N)(f:Cluster u→ℂ):
    (∑i:Fin N,f (cluster u i))=∑p:Cluster u,(multiplicityAt u p:ℂ)*f p:=by
  have h:=Finset.sum_fiberwise' (univ:Finset (Fin N)) (cluster u) f
  simpa only [Finset.sum_const,nsmul_eq_mul,multiplicityAt] using h.symm

/-- Ordered tangent colors descend to the weighted symplectic pairing
of clusters: multiplicity is a genuine physical integer and does not
vanish over the complex numbers. -/
def clusterForm (u:configuration N)(h:ℂ)(f g:Cluster u→Bool→ℂ):ℂ:=
  h*∑p:Cluster u,(multiplicityAt u p:ℂ)*(f p false*g p true-f p true*g p false)

theorem physical_cluster_form (u:configuration N)(h:ℂ)(P Q:invariantRing N):
    MvPolynomial.eval u (braneBracket (C h) 0 P.val Q.val)=
    clusterForm u h (clusterDifferential u P) (clusterDifferential u Q):=by
  rw [braneBracket,halfBracket,halfBracket]
  simp only [zero_mul,sub_zero,map_mul,map_sub,map_sum,MvPolynomial.eval_C]
  rw [←Finset.sum_sub_distrib]
  let f:=clusterDifferential u P
  let g:=clusterDifferential u Q
  have one(i:Fin N):
    MvPolynomial.eval u (pderiv (i,false) P.val)*MvPolynomial.eval u (pderiv (i,true) Q.val)-
    MvPolynomial.eval u (pderiv (i,false) Q.val)*MvPolynomial.eval u (pderiv (i,true) P.val)=
    f (cluster u i) false*g (cluster u i) true-f (cluster u i) true*g (cluster u i) false:=by
    dsimp only [f,g];simp only [differential_at,jet];ring
  rw [Finset.sum_congr rfl (fun i _=>one i)]
  exact congrArg (h*·) (group_by_clusters u (fun p=>f p false*g p true-f p true*g p false))

#print axioms surjective_cluster_differential
#print axioms physical_cluster_form
end AdS4CFT3.M2HiggsMixedTrace

