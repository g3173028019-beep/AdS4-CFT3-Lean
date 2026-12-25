import AdS4CFT3.M2HiggsCollisionPoissonRank
import AdS4CFT3.M2HiggsCenterPoisson
/-! # The relative physical symplectic form on coincident clusters
The removed translational gradient is the brane-counting mean, not
the unweighted mean over distinct clusters. We compute the radical
of the actual traceless Poisson pairing before counting dimensions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def meanGradient (u:configuration N)(f:Cluster u→Bool→ℂ)(s:Bool):ℂ:=
  (N:ℂ)⁻¹*∑i:Fin N,f (cluster u i) s

theorem mean_by_multiplicity (u:configuration N)(f:Cluster u→Bool→ℂ)(s:Bool):
    meanGradient u f s=(N:ℂ)⁻¹*∑q:Cluster u,(multiplicityAt u q:ℂ)*f q s:=by
  exact congrArg ((N:ℂ)⁻¹*·) (group_by_clusters u (fun q=>f q s))

def relativeSlope (u:configuration N)(f:Cluster u→Bool→ℂ)(q:Cluster u)(s:Bool):ℂ:=
  f q s-meanGradient u f s

theorem projected_labeled_area (r:ℂ)(x y z w:Fin N→ℂ):
    (∑i:Fin N,x i*w i)-r*(∑i:Fin N,x i)*(∑i:Fin N,w i)-
      ((∑i:Fin N,z i*y i)-r*(∑i:Fin N,z i)*(∑i:Fin N,y i))=
    ∑i:Fin N,((x i-r*∑j:Fin N,x j)*w i-(y i-r*∑j:Fin N,y j)*z i):=by
  have half (a b:Fin N→ℂ):(∑i:Fin N,(a i-r*∑j:Fin N,a j)*b i)=
    (∑i:Fin N,a i*b i)-r*(∑i:Fin N,a i)*(∑i:Fin N,b i):=by
      simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_sub_distrib,half,half]
  have commute:(∑i:Fin N,y i*z i)=∑i:Fin N,z i*y i:=Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [commute];ring

theorem physical_relative_cluster_form (u:configuration N)(h:ℂ)(P Q:invariantRing N):
    MvPolynomial.eval u (braneBracket (C h) (rho N) P.val Q.val)=
    clusterForm u h (relativeSlope u (clusterDifferential u P)) (clusterDifferential u Q):=by
  rw [braneBracket,halfBracket,halfBracket]
  simp only [map_mul,map_sub,map_sum,MvPolynomial.eval_C,rho]
  unfold clusterForm
  rw [←group_by_clusters u]
  simp only [relativeSlope,meanGradient,differential_at,jet]
  apply congrArg (h*·)
  exact projected_labeled_area ((N:ℂ)⁻¹) _ _ _ _

theorem mean_of_translation [NeZero N] (u:configuration N)(a:Bool→ℂ)(s:Bool):
    meanGradient u (fun _=>a) s=a s:=by
  have hn:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  rw [meanGradient,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem projection_kills_iff_translation [NeZero N] (u:configuration N)(f:Cluster u→Bool→ℂ):
    relativeSlope u f=0 ↔ ∃a:Bool→ℂ,f=fun _=>a:=by
  constructor
  · intro z;use meanGradient u f;funext p s
    exact sub_eq_zero.mp (congrFun (congrFun z p) s)
  · rintro ⟨a,rfl⟩;funext p s;simp [relativeSlope,mean_of_translation]

def relativeInvisible (u:configuration N)(h:ℂ)(P:invariantRing N):Prop:=
  ∀Q:invariantRing N,MvPolynomial.eval u (braneBracket (C h) (rho N) P.val Q.val)=0

/-- Exactly the two constant cluster slopes are undetectable by the
physical interacting Poisson form, in addition to zero-differential
functions. Multiplicity weighting neither adds nor removes clusters. -/
theorem relative_radical_is_translation [NeZero N] (u:configuration N)(h:ℂ)(hn:h≠0)(P:invariantRing N):
    relativeInvisible u h P ↔ ∃a:Bool→ℂ,clusterDifferential u P=fun _=>a:=by
  rw [←projection_kills_iff_translation,←full_cluster_nondegenerate u h hn]
  constructor
  · intro hyp g;obtain ⟨Q,rfl⟩:=surjective_cluster_differential u g
    rw [←physical_relative_cluster_form];exact hyp Q
  · intro hyp Q;rw [physical_relative_cluster_form];exact hyp _

#print axioms physical_relative_cluster_form
#print axioms relative_radical_is_translation
end AdS4CFT3.M2HiggsMixedTrace

