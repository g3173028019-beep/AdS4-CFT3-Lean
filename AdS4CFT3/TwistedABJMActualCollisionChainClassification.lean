import AdS4CFT3.TwistedABJMCollisionPathImbalance
/-! # Actual finite limits have odd alternating collision chains
The connected component of a finite limiting pole graph has no exterior
collision by maximality. Applying the original Bethe product before
the limit fixes its determinant exactly, even though interior ratios
may diverge or vanish. Under the nonresonance and non-torsion conditions,
distinct limiting lower and upper spectra therefore have imbalance one,
and the common amplitude is fixed by an ordinary k-th or inverse k-th
power. This is a necessary classification of all simple finite-limit
singular sectors, not just the explicitly resolved V branch. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem original_component_has_no_exterior_collisions {a b:ℂ}(ξ η:J→ℂ)(root:J):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    (∀i∈L,∀j∈univ\U,η j≠a*ξ i ∧ η j≠b*ξ i) ∧
      (∀j∈U,∀i∈univ\L,η j≠a*ξ i ∧ η j≠b*ξ i):=by
  intro L U
  constructor
  · intro i hi j hj
    have R:poleReach a b ξ η root (.inl i):=(mem_filter.mp hi).2
    have n:j∉U:=(mem_sdiff.mp hj).2
    constructor
    · intro e;exact n (mem_filter.mpr ⟨mem_univ _,R.tail (Or.inl e)⟩)
    · intro e;exact n (mem_filter.mpr ⟨mem_univ _,R.tail (Or.inr e)⟩)
  · intro j hj i hi
    have R:poleReach a b ξ η root (.inr j):=(mem_filter.mp hj).2
    have n:i∉L:=(mem_sdiff.mp hi).2
    constructor
    · intro e;exact n (mem_filter.mpr ⟨mem_univ _,R.tail (Or.inl e)⟩)
    · intro e;exact n (mem_filter.mpr ⟨mem_univ _,R.tail (Or.inr e)⟩)

theorem original_component_determinant_from_regular_sequence {a b τ:ℂ}(na:a≠0)(nb:b≠0)
    (k:ℕ)(t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(ξ η:J→ℂ)
    (hx:Tendsto x F (𝓝 ξ))(hy:Tendsto y F (𝓝 η))(nx:∀i,ξ i≠0)
    (S:∀ᶠz in F,solutions k τ (pairedMass a b (t z)) (x z) (y z))(root:J):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    (∏i∈L,(ξ i)^k)=τ^U.card*(∏j∈U,(η j)^k):=by
  intro L U
  have ⟨A,B⟩:=original_component_has_no_exterior_collisions (a:=a) (b:=b) ξ η root
  have X(i:J):Tendsto (fun z=>x z i) F (𝓝 (ξ i)):=(tendsto_pi_nhds.mp hx) i
  have Y(j:J):Tendsto (fun z=>y z j) F (𝓝 (η j)):=(tendsto_pi_nhds.mp hy) j
  have boundary(i j:J)(h:η j≠a*ξ i ∧ η j≠b*ξ i):
      NoncollisionBoundary a b F (fun z=>y z j/x z i):=
    Or.inl ⟨η j/ξ i,fun E=>h.1 ((div_eq_iff (nx i)).mp E),
      fun E=>h.2 ((div_eq_iff (nx i)).mp E),(Y j).div (X i) (nx i)⟩
  exact actual_finite_component_determinant na nb k t ht x y ξ η L U S (fun i _=>X i) (fun j _=>Y j)
    (fun i hi j hj=>boundary i j (A i hi j hj))
    (fun j hj i hi=>boundary i j (B j hj i hi))

theorem genuine_finite_distinct_collision_odd_chain {a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (k:ℕ)(hk:0<k)
    (T:∀n:ℤ,(a/b)^n=1→n=0)
    (Res:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(ξ η:J→ℂ)
    (hx:Tendsto x F (𝓝 ξ))(hy:Tendsto y F (𝓝 η))(nx:∀i,ξ i≠0)
    (ix:Function.Injective ξ)(iy:Function.Injective η)
    (S:∀ᶠz in F,solutions k τ (pairedMass a b (t z)) (x z) (y z))(root:J):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    (L.card=U.card+1 ∧ ∃n:ℤ,(ξ root)^k=τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ))) ∨
    (U.card=L.card+1 ∧ ∃n:ℤ,((ξ root)⁻¹)^k=τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ))):=by
  intro L U
  have D:=original_component_determinant_from_regular_sequence na nb k t ht x y ξ η hx hy nx S root
  have imb:=nonresonant_collision_chain_has_one_imbalance na nb k ξ η root (nx root) T ix iy Res D
  change L.card=U.card+1 ∨ U.card=L.card+1 at imb
  obtain ⟨n,E⟩:=finite_component_root_scale na nb nt k ξ η root (nx root) L U
      (fun i hi=>(mem_filter.mp hi).2) (fun j hj=>(mem_filter.mp hj).2) D
  rcases imb with h|h
  · refine Or.inl ⟨h,n,?_⟩
    have d:((L.card:ℤ)-(U.card:ℤ))=1:=by omega
    rw [d,one_mul,zpow_natCast] at E
    exact E
  · refine Or.inr ⟨h,n,?_⟩
    have d:((L.card:ℤ)-(U.card:ℤ))= -1:=by omega
    rw [d,neg_one_mul,zpow_neg,zpow_natCast,←inv_pow] at E
    exact E

theorem simple_rank_two_collision_component_shape {a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (k:ℕ)(hk:0<k)(T:∀n:ℤ,(a/b)^n=1→n=0)
    (Res:∀m:ℕ,0<m→m≤2→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→Fin 2→ℂ)(ξ η:Fin 2→ℂ)
    (hx:Tendsto x F (𝓝 ξ))(hy:Tendsto y F (𝓝 η))(nx:∀i,ξ i≠0)
    (ix:Function.Injective ξ)(iy:Function.Injective η)
    (S:∀ᶠz in F,solutions k τ (pairedMass a b (t z)) (x z) (y z))(root j:Fin 2)
    (e:η j=a*ξ root∨η j=b*ξ root):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    (L.card=2 ∧ U.card=1) ∨ (L.card=1 ∧ U.card=2):=by
  intro L U
  have H:=genuine_finite_distinct_collision_odd_chain na nb nt k hk T
    (fun m hm hc=>Res m hm (by simpa using hc)) t ht x y ξ η hx hy nx ix iy S root
  have lp:0<L.card:=card_pos.mpr ⟨root,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
  have up:0<U.card:=card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.single e⟩⟩
  have l2:L.card≤2:=by simpa using card_le_univ L
  have u2:U.card≤2:=by simpa using card_le_univ U
  change (L.card=U.card+1 ∧ ∃n:ℤ,(ξ root)^k=τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ))) ∨
    (U.card=L.card+1 ∧ ∃n:ℤ,((ξ root)⁻¹)^k=τ^U.card*b^(k*U.card)*(a/b)^(n*(k:ℤ))) at H
  rcases H with ⟨H,_⟩|⟨H,_⟩ <;>omega

#print axioms genuine_finite_distinct_collision_odd_chain
#print axioms simple_rank_two_collision_component_shape
end AdS4CFT3.Twisted.CyclicSector.Star

