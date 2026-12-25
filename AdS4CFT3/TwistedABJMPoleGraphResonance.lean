import AdS4CFT3.TwistedABJMClusterRadialLimit
/-! # Chiral collision graph and the discrete radial resonance condition
At the reciprocal limit every exceptional link has ratio a or b.
In a connected bipartite cluster all normalized root shapes lie in
one multiplicative orbit c·(a/b)^Z on the lower node and
bc·(a/b)^Z on the upper node. For a balanced cluster, its normalized
CS determinant equation therefore becomes a discrete resonance
relation depending only on two fugacities, level, twist and the
integer path exponents, not on the common radial scale.
This is a necessary condition under the stated cluster limit; no
global compactness of arbitrary root sequences is presumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {J:Type*}[Fintype J][DecidableEq J]

def collisionStep (a b:ℂ)(ξ η:J→ℂ):J⊕J→J⊕J→Prop
  | .inl i,.inr j=>η j=a*ξ i ∨ η j=b*ξ i
  | .inr j,.inl i=>η j=a*ξ i ∨ η j=b*ξ i
  | _,_=>False

def poleExponentOrbit (a b c:ℂ)(ξ η:J→ℂ)(v:J⊕J):Prop:=
  match v with
  | .inl i=>∃n:ℤ,ξ i=c*(a/b)^n
  | .inr j=>∃n:ℤ,η j=b*c*(a/b)^n

theorem exceptional_edge_preserves_exponent_orbit {a b c:ℂ}(na:a≠0)(nb:b≠0)
    {ξ η:J→ℂ}{v w:J⊕J}(p:poleExponentOrbit a b c ξ η v)(e:collisionStep a b ξ η v w):
    poleExponentOrbit a b c ξ η w:=by
  have h: a/b≠0:=div_ne_zero na nb
  rcases v with i|j <;>rcases w with i'|j'
  · exact False.elim e
  · obtain ⟨n,E⟩:=p;rcases e with e|e
    · refine ⟨n+1,?_⟩
      rw [e,E,zpow_add₀ h,zpow_one];field_simp [nb]
    · exact ⟨n,by rw [e,E];ring⟩
  · obtain ⟨n,E⟩:=p;rcases e with e|e
    · refine ⟨n-1,?_⟩
      have eq:ξ i'=η j/a:=by rw [e];field_simp [na]
      rw [eq,E,zpow_sub₀ h,zpow_one];field_simp [na,nb]
    · refine ⟨n,?_⟩
      have eq:ξ i'=η j/b:=by rw [e];field_simp [nb]
      rw [eq,E];field_simp [nb]
  · exact False.elim e

theorem path_of_singular_edges_gives_exponents {a b:ℂ}(na:a≠0)(nb:b≠0)
    (ξ η:J→ℂ)(root:J){v:J⊕J}
    (path:Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) v):
    poleExponentOrbit a b (ξ root) ξ η v:=by
  induction path with
  | refl=>exact ⟨0,by simp⟩
  | tail _ e ih=>exact exceptional_edge_preserves_exponent_orbit na nb ih e

theorem singular_shape_coordinates {a b:ℂ}(na:a≠0)(nb:b≠0)
    (ξ η:J→ℂ)(root:J)(L U:Finset J)
    (l:∀i∈L,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inl i))
    (u:∀j∈U,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inr j)):
    ∃p q:J→ℤ, (∀i∈L,ξ i=ξ root*(a/b)^(p i)) ∧
      (∀j∈U,η j=b*ξ root*(a/b)^(q j)):=by
  classical
  have A(i:J)(hi:i∈L):∃n:ℤ,ξ i=ξ root*(a/b)^n:=path_of_singular_edges_gives_exponents na nb ξ η root (l i hi)
  have B(j:J)(hj:j∈U):∃n:ℤ,η j=b*ξ root*(a/b)^n:=path_of_singular_edges_gives_exponents na nb ξ η root (u j hj)
  let p(i:J):ℤ:=if hi:i∈L then (A i hi).choose else 0
  let q(j:J):ℤ:=if hj:j∈U then (B j hj).choose else 0
  exact ⟨p,q,fun i hi=>by simpa [p,hi] using (A i hi).choose_spec,fun j hj=>by simpa [q,hj] using (B j hj).choose_spec⟩

private theorem product_of_integer_powers {w:ℂ}(nw:w≠0)(s:Finset J)(p:J→ℤ):
    (∏i∈s,w^(p i))=w^(∑i∈s,p i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ nw]

theorem balanced_pole_graph_requires_resonance {a b τ:ℂ}(na:a≠0)(nb:b≠0)
    (k:ℕ)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)(L U:Finset J)(balanced:L.card=U.card)
    (l:∀i∈L,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inl i))
    (u:∀j∈U,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inr j))
    (det:(∏i∈L,(ξ i)^k)=τ^U.card*∏j∈U,(η j)^k):
    ∃n:ℤ,τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ))=1:=by
  obtain ⟨p,q,P,Q⟩:=singular_shape_coordinates na nb ξ η root L U l u
  let w:=a/b
  let c:=ξ root
  let m:=U.card
  let A:=∑i∈L,p i
  let B:=∑j∈U,q j
  have nw:w≠0:=div_ne_zero na nb
  have left:(∏i∈L,ξ i)=c^m*w^A:=by
    rw [show (∏i∈L,ξ i)=∏i∈L,c*w^(p i) from prod_congr rfl P]
    rw [prod_mul_distrib,prod_const,balanced,product_of_integer_powers nw]
  have right:(∏j∈U,η j)=b^m*c^m*w^B:=by
    rw [show (∏j∈U,η j)=∏j∈U,b*c*w^(q j) from prod_congr rfl Q]
    rw [prod_mul_distrib,prod_const,mul_pow,product_of_integer_powers nw]
  have E:=det
  rw [Finset.prod_pow,Finset.prod_pow,left,right,mul_pow,mul_pow,mul_pow] at E
  have C:(c^m)^k≠0:=pow_ne_zero _ (pow_ne_zero _ nr)
  have EE:(w^A)^k=τ^m*(b^m)^k*(w^B)^k:=by
    apply mul_left_cancel₀ C
    calc
      _= (c^m)^k*(w^A)^k:=rfl
      _=τ^m*((b^m)^k*(c^m)^k*(w^B)^k):=E
      _=_:=by ring
  refine ⟨B-A,?_⟩
  change τ^m*b^(k*m)*w^((B-A)*(k:ℤ))=1
  rw [zpow_mul,zpow_natCast,zpow_sub₀ nw,div_pow]
  have BB:(b^m)^k=b^(k*m):=by rw [←pow_mul,Nat.mul_comm]
  rw [←BB,←mul_div_assoc]
  exact (div_eq_iff (pow_ne_zero k (zpow_ne_zero _ nw))).mpr (by rw [one_mul];exact EE.symm)

#print axioms path_of_singular_edges_gives_exponents
#print axioms balanced_pole_graph_requires_resonance
end AdS4CFT3.Twisted.CyclicSector

