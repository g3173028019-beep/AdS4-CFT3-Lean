import AdS4CFT3.TwistedABJMPoleGraphResonance
import AdS4CFT3.TwistedABJMPairedBoundaryCluster
/-! # Finite singular component classification: amplitude is fixed
For a connected nonzero limiting collision component with n lower and
m upper roots, the original determinant equation fixes the amplitude
to an integer monomial of the holonomies raised to k(n−m).
When n=m it gives the radial-style resonance; when n≠m there are only
finitely many possible common amplitudes for each graph exponent
assignment. The graph may have distinct components and the equation
is a necessary condition, not a sufficiency assertion for every seed. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]

private theorem product_integer_exponents {w:ℂ}(nw:w≠0)(L:Finset J)(p:J→ℤ):
    (∏i∈L,w^(p i))=w^(∑i∈L,p i):=by
  induction L using Finset.induction_on with
  | empty=>simp
  | insert i L hi ih=>rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ nw]

theorem finite_component_root_scale {a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)(k:ℕ)
    (ξ η:J→ℂ)(root:J)(nr:ξ root≠0)(L U:Finset J)
    (l:∀i∈L,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inl i))
    (u:∀j∈U,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inr j))
    (det:(∏i∈L,(ξ i)^k)=τ^U.card*∏j∈U,(η j)^k):
    ∃n:ℤ,(ξ root)^(((L.card:ℤ)-(U.card:ℤ))*(k:ℤ))=
      τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ)):=by
  obtain ⟨p,q,P,Q⟩:=singular_shape_coordinates na nb ξ η root L U l u
  let w:=a/b;let c:=ξ root;let A:=∑i∈L,p i;let B:=∑j∈U,q j
  have nw:w≠0:=div_ne_zero na nb
  have left:(∏i∈L,ξ i)=c^L.card*w^A:=by
    rw [show (∏i∈L,ξ i)=∏i∈L,c*w^(p i) from prod_congr rfl P]
    rw [prod_mul_distrib,prod_const,product_integer_exponents nw]
  have right:(∏j∈U,η j)=b^U.card*c^U.card*w^B:=by
    rw [show (∏j∈U,η j)=∏j∈U,b*c*w^(q j) from prod_congr rfl Q]
    rw [prod_mul_distrib,prod_const,mul_pow,product_integer_exponents nw]
  have E:=det
  rw [Finset.prod_pow,Finset.prod_pow,left,right,mul_pow,mul_pow,mul_pow] at E
  refine ⟨B-A,?_⟩
  change c^(((L.card:ℤ)-(U.card:ℤ))*(k:ℤ))=τ^U.card*b^(k*U.card)*w^((B-A)*(k:ℤ))
  rw [zpow_mul,zpow_natCast,zpow_sub₀ nr,zpow_natCast,zpow_natCast,div_pow]
  rw [zpow_mul,zpow_natCast,zpow_sub₀ nw,div_pow]
  have BB:(b^U.card)^k=b^(k*U.card):=by rw [←pow_mul,Nat.mul_comm]
  rw [←BB]
  field_simp [pow_ne_zero k (pow_ne_zero U.card nr),pow_ne_zero k (zpow_ne_zero A nw)]
  linear_combination E

theorem unbalanced_component_positive_power_equation {a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (k:ℕ)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)(L U:Finset J)(h:U.card≤L.card)
    (l:∀i∈L,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inl i))
    (u:∀j∈U,Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) (.inr j))
    (det:(∏i∈L,(ξ i)^k)=τ^U.card*∏j∈U,(η j)^k):
    ∃n:ℤ,(ξ root)^(k*(L.card-U.card))=τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ)):=by
  obtain ⟨n,E⟩:=finite_component_root_scale na nb nt k ξ η root nr L U l u det
  refine ⟨n,?_⟩
  rw [←Int.ofNat_sub h,←Int.natCast_mul,zpow_natCast,Nat.mul_comm] at E
  exact E

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_finite_component_determinant {a b τ:ℂ}(na:a≠0)(nb:b≠0)
    (k:ℕ)(t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(ξ η:J→ℂ)(L U:Finset J)
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (NX:∀i∈L,Tendsto (fun q=>x q i) F (𝓝 (ξ i)))
    (NY:∀j∈U,Tendsto (fun q=>y q j) F (𝓝 (η j)))
    (low:∀i∈L,∀j∈univ\U,NoncollisionBoundary a b F (fun q=>y q j/x q i))
    (high:∀j∈U,∀i∈univ\L,NoncollisionBoundary a b F (fun q=>y q j/x q i)):
    (∏i∈L,(ξ i)^k)=τ^U.card*∏j∈U,(η j)^k:=by
  obtain ⟨LC,UC⟩:=external_cluster_blocks_normalize na nb t ht x y L U low high
  have P:Tendsto (fun q=>∏i∈L,(x q i)^k) F (𝓝 (∏i∈L,(ξ i)^k)):=
    tendsto_finsetProd L (fun i hi=>(NX i hi).pow k)
  have Q:Tendsto (fun q=>∏j∈U,(y q j)^k) F (𝓝 (∏j∈U,(η j)^k)):=
    tendsto_finsetProd U (fun j hj=>(NY j hj).pow k)
  have p:=(P.mul LC);rw [mul_one] at p
  have c:Tendsto (fun _ : ι=>τ^U.card) F (𝓝 (τ^U.card)):=tendsto_const_nhds
  have q:= (c.mul Q).mul UC
  rw [mul_one] at q
  have eq:(fun z=>(∏i∈L,(x z i)^k)*outsideLower (pairedMass a b (t z)) (x z) (y z) L U)=ᶠ[F]
      (fun z=>τ^U.card*(∏j∈U,(y z j)^k)*outsideUpper (pairedMass a b (t z)) (x z) (y z) L U):=
    S.mono (fun z h=>physical_cluster_det_conservation h L U)
  exact tendsto_nhds_unique p (q.congr' eq.symm)

#print axioms finite_component_root_scale
#print axioms actual_finite_component_determinant
end AdS4CFT3.Twisted.CyclicSector.Star

