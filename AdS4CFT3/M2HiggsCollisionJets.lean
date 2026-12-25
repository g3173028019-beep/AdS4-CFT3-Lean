import AdS4CFT3.M2HiggsMixedTraceGeometricPoints
import AdS4CFT3.M2HiggsMixedTraceHamiltonian
/-! # Prescribing invariant first jets on the distinct brane clusters
At any configuration, including repeated coincident branes, we build
polynomial single-particle insertions whose gradients are independently
prescribed on each distinct pair (x,y). Squaring an ordinary point
separator kills its first derivative on all undesired clusters. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
def atom (u:configuration N)(i:Fin N):configuration 1:=fun a=>u (i,a.2)
def occupied (u:configuration N):Finset (configuration 1):=univ.image (atom u)
abbrev Cluster (u:configuration N):=↥(occupied u)
def cluster (u:configuration N)(i:Fin N):Cluster u:=⟨atom u i,Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

def singleSite (i:Fin N):Functions 1→ₐ[ℂ] Functions N:=MvPolynomial.rename (fun a=>(i,a.2))
def sumAtoms (N:ℕ)(P:Functions 1):Functions N:=∑i:Fin N,singleSite i P

theorem atom_value (u:configuration N)(i:Fin N)(P:Functions 1):
    MvPolynomial.eval u (singleSite i P)=MvPolynomial.eval (atom u i) P:=MvPolynomial.eval_rename _ _ _
theorem traced_atom_invariant (N:ℕ)(P:Functions 1):sumAtoms N P∈invariantRing N:=by
  intro g;rw [sumAtoms,map_sum]
  have rel(i:Fin N):action g (singleSite i P)=singleSite (g i) P:=by rw [action,singleSite,MvPolynomial.rename_rename];rfl
  simp only [rel];exact Equiv.sum_comp g (fun i=>singleSite i P)

theorem captured_derivative (i:Fin N)(s:Bool)(P:Functions 1):
    pderiv (i,s) (singleSite i P)=singleSite i (pderiv (0,s) P):=by
  have inj:Function.Injective (fun a:Coordinate 1=>(i,a.2)):=by
    intro a b e;exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun q:Coordinate N=>q.2) e)
  exact MvPolynomial.pderiv_rename inj (0,s) P

theorem missed_derivative (i j:Fin N)(s:Bool)(ne:i≠j)(P:Functions 1):
    pderiv (i,s) (singleSite j P)=0:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [show singleSite j (C c)=C c from (singleSite j).commutes c,pderiv_C]
  | add P Q p q=>rw [map_add,map_add,p,q,add_zero]
  | mul_X P a p=>
    rw [map_mul,show singleSite j (X a)=X (j,a.2) from MvPolynomial.rename_X _ _,pderiv_mul,p,
      pderiv_X_of_ne (by intro e;exact ne.symm (congrArg Prod.fst e))];ring

theorem atom_sum_derivative (i:Fin N)(s:Bool)(P:Functions 1):
    pderiv (i,s) (sumAtoms N P)=singleSite i (pderiv (0,s) P):=by
  rw [sumAtoms,map_sum,Finset.sum_eq_single i,captured_derivative]
  · intro j _ ne;exact missed_derivative i j s ne.symm P
  · simp

def pointJet (S:Finset (configuration 1))(p:configuration 1)(s:Bool):Functions 1:=
  (X (0,s)-C (p (0,s)))*(isolate S p)^2

theorem point_jet_response (S:Finset (configuration 1))(p q:configuration 1)(s r:Bool)(mem:q∈S):
    MvPolynomial.eval q (pderiv (0,r) (pointJet S p s))=
      if p=q ∧ s=r then 1 else 0:=by
  simp only [pointJet,pderiv_mul,pderiv_pow,map_sub,pderiv_C,sub_zero,pderiv_X,Pi.single_apply,
    map_add,map_mul,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,isolate_on S p q mem]
  by_cases eq:p=q <;>by_cases same:s=r <;>simp_all

def clusterJet (u:configuration N)(p:Cluster u)(s:Bool):invariantRing N:=
  ⟨sumAtoms N (pointJet (occupied u) p.val s),traced_atom_invariant N _⟩
def jet (u:configuration N)(P:Functions N)(i:Fin N)(s:Bool):ℂ:=
  MvPolynomial.eval u (pderiv (i,s) P)

theorem cluster_jet_evaluation (u:configuration N)(p:Cluster u)(s r:Bool)(i:Fin N):
    jet u (clusterJet u p s).val i r=if p=cluster u i ∧ s=r then 1 else 0:=by
  change MvPolynomial.eval u (pderiv (i,r) (sumAtoms N _))=_
  rw [atom_sum_derivative,atom_value]
  have mem:atom u i∈occupied u:=(cluster u i).property
  rw [point_jet_response _ _ (atom u i) _ _ mem]
  have eq:p.val=atom u i ↔ p=cluster u i:=⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  by_cases e:p=cluster u i
  · subst p;simp [cluster]
  · simp [e,mt eq.mp e]

def realizeJet (u:configuration N)(f:Cluster u→Bool→ℂ):invariantRing N:=
   ∑p:Cluster u,∑s:Bool,(f p s) • clusterJet u p s

theorem all_cluster_jets_realized (u:configuration N)(f:Cluster u→Bool→ℂ)(i:Fin N)(s:Bool):
    jet u (realizeJet u f).val i s=f (cluster u i) s:=by
  let J:invariantRing N→ₗ[ℂ]ℂ:=(MvPolynomial.aeval u).toLinearMap.comp
    ((pderiv (i,s)).toLinearMap.comp (invariantRing N).val.toLinearMap)
  change J (realizeJet u f)=_
  rw [realizeJet,map_sum]
  simp only [map_sum,map_smul,smul_eq_mul]
  have one (p:Cluster u)(r:Bool):J (clusterJet u p r)=if p=cluster u i ∧ r=s then 1 else 0:=
    cluster_jet_evaluation u p r s i
  simp only [one,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single (cluster u i)]
  · simp
  · intro p _ ne;simp [ne]
  · simp

#print axioms captured_derivative
#print axioms point_jet_response
#print axioms all_cluster_jets_realized
end AdS4CFT3.M2HiggsMixedTrace

