import AdS4CFT3.TwistedABJMPairedBoundaryCluster
import AdS4CFT3.TwistedABJMPoleGraphResonance
/-! # Excluding a normalized escaping scale without assuming a fixed sector
All roots are divided by the same radial scale. Some normalized limits
may be zero. Each connected component of the nonzero limiting pole
graph is an actual separately balanced cluster because all its
exterior matter links converge to one. The discrete resonance
condition from that component can then rule out the entire escaping
scale. This theorem starts with a convergent normalized shape; an
unbounded-family compactness extraction is a further argument. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Filter Complex
variable {ι:Type*}{F:Filter ι}[NeBot F]
variable {J:Type*}[Fintype J][DecidableEq J]

private def connectedLower (a b:ℂ)(ξ η:J→ℂ)(v:J⊕J):Finset J:=
  univ.filter (fun i=>Relation.ReflTransGen (collisionStep a b ξ η) v (.inl i))
private def connectedUpper (a b:ℂ)(ξ η:J→ℂ)(v:J⊕J):Finset J:=
  univ.filter (fun j=>Relation.ReflTransGen (collisionStep a b ξ η) v (.inr j))

theorem collision_edges_symmetric (a b:ℂ)(ξ η:J→ℂ):
    Symmetric (collisionStep a b ξ η):=by
  intro v w;cases v <;>cases w <;>exact id

private theorem nonzero_along_singular_path {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ){v w:J⊕J}
    (H:Relation.ReflTransGen (collisionStep a b ξ η) v w)(nv:Sum.elim ξ η v≠0):
    Sum.elim ξ η w≠0:=by
  induction H with
  | refl=>exact nv
  | @tail b₀ c₀ h e ih=>
    rcases b₀ with i|j <;>rcases c₀ with i'|j'
    · exact False.elim e
    · rcases e with e|e
      · change η j'≠0;rw [e];exact mul_ne_zero na ih
      · change η j'≠0;rw [e];exact mul_ne_zero nb ih
    · change ξ i'≠0;intro bad
      rcases e with e|e <;>apply ih <;>change η j=0 <;>rw [e,bad,mul_zero]
    · exact False.elim e

private theorem reverse_singular_path (a b:ℂ)(ξ η:J→ℂ){v w:J⊕J}
    (H:Relation.ReflTransGen (collisionStep a b ξ η) v w):
    Relation.ReflTransGen (collisionStep a b ξ η) w v:=by
  induction H with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ e ih=>exact (Relation.ReflTransGen.single (collision_edges_symmetric a b ξ η e)).trans ih

private theorem ratio_as_normalized {s x y X Z:ι→ℂ}
    (sc:∀ᶠq in F,x q=s q*X q ∧ y q=s q*Z q)(sn:∀ᶠq in F,s q≠0):
    (fun q=>y q/x q)=ᶠ[F](fun q=>Z q/X q):=by
  filter_upwards [sc,sn] with q c n;rw [c.1,c.2,mul_div_mul_left _ _ n]

private theorem exterior_from_shape {a b:ℂ}(na:a≠0)(nb:b≠0)
    (x y X Z:ι→J→ℂ)(ξ η:J→ℂ)(s:ι→ℂ)
    (scale:∀ᶠq in F,(∀i,x q i=s q*X q i) ∧ (∀j,y q j=s q*Z q j))
    (sn:∀ᶠq in F,s q≠0)(nz:∀ᶠq in F,(∀i,x q i≠0) ∧ ∀j,y q j≠0)
    (NX:∀i,Tendsto (fun q=>X q i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun q=>Z q j) F (𝓝 (η j)))
    (v:J⊕J)(nv:Sum.elim ξ η v≠0):
    let L:=connectedLower a b ξ η v
    let U:=connectedUpper a b ξ η v
    (∀i∈L,∀j∈univ\U,NoncollisionBoundary a b F (fun q=>y q j/x q i)) ∧
    (∀j∈U,∀i∈univ\L,NoncollisionBoundary a b F (fun q=>y q j/x q i)):=by
  let L:=connectedLower a b ξ η v;let U:=connectedUpper a b ξ η v
  have LM(i:J)(h:i∈L):Relation.ReflTransGen (collisionStep a b ξ η) v (.inl i):=(mem_filter.mp h).2
  have UM(j:J)(h:j∈U):Relation.ReflTransGen (collisionStep a b ξ η) v (.inr j):=(mem_filter.mp h).2
  have eq(i j:J):(fun q=>y q j/x q i)=ᶠ[F](fun q=>Z q j/X q i):=
    ratio_as_normalized (scale.mono (fun q H=>⟨H.1 i,H.2 j⟩)) sn
  constructor
  · intro i hi j hj
    have nξ:ξ i≠0:=nonzero_along_singular_path na nb ξ η (LM i hi) nv
    have notedge:¬(η j=a*ξ i ∨ η j=b*ξ i):=by
      intro e;apply (mem_sdiff.mp hj).2;exact mem_filter.mpr ⟨mem_univ _,(LM i hi).tail e⟩
    refine Or.inl ⟨η j/ξ i,?_,?_,((NZ j).div (NX i) nξ).congr' (eq i j).symm⟩
    · intro E;exact notedge (Or.inl ((div_eq_iff nξ).mp E))
    · intro E;exact notedge (Or.inr ((div_eq_iff nξ).mp E))
  · intro j hj i hi
    have nη:η j≠0:=nonzero_along_singular_path na nb ξ η (UM j hj) nv
    have notedge:¬(η j=a*ξ i ∨ η j=b*ξ i):=by
      intro e;apply (mem_sdiff.mp hi).2;exact mem_filter.mpr ⟨mem_univ _,(UM j hj).tail e⟩
    by_cases nξ:ξ i=0
    · apply Or.inr
      have T: Tendsto (fun q=>X q i/Z q j) F (𝓝 0):=by
        have P:=(NX i).div (NZ j) nη
        rw [nξ,zero_div] at P
        exact P.congr' (.of_forall (fun _=>rfl))
      refine ⟨T.congr' ?_,nz.mono (fun q H=>div_ne_zero (H.2 j) (H.1 i))⟩
      filter_upwards [eq i j] with q he
      rw [he,inv_div]
    · refine Or.inl ⟨η j/ξ i,?_,?_,((NZ j).div (NX i) nξ).congr' (eq i j).symm⟩
      · intro e;exact notedge (Or.inl ((div_eq_iff nξ).mp e))
      · intro e;exact notedge (Or.inr ((div_eq_iff nξ).mp e))

theorem normalized_escaping_family_forced_resonance (k:ℕ)(hk:0<k){a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y X Z:ι→J→ℂ)(ξ η:J→ℂ)(s:ι→ℂ)
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (scale:∀ᶠq in F,(∀i,x q i=s q*X q i) ∧ (∀j,y q j=s q*Z q j))
    (sn:∀ᶠq in F,s q≠0)(nz:∀ᶠq in F,(∀i,x q i≠0) ∧ ∀j,y q j≠0)
    (radial:Tendsto s F (𝓝 0) ∨ Tendsto (fun q=>(s q)⁻¹) F (𝓝 0))
    (NX:∀i,Tendsto (fun q=>X q i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun q=>Z q j) F (𝓝 (η j)))
    (v:J⊕J)(nv:Sum.elim ξ η v≠0):
    ∃m:ℕ,0<m ∧ m≤Fintype.card J ∧ ∃n:ℤ,τ^m*b^(k*m)*(a/b)^(n*(k:ℤ))=1:=by
  let L:=connectedLower a b ξ η v;let U:=connectedUpper a b ξ η v
  have LM(i:J)(hi:i∈L):Relation.ReflTransGen (collisionStep a b ξ η) v (.inl i):=(mem_filter.mp hi).2
  have UM(j:J)(hj:j∈U):Relation.ReflTransGen (collisionStep a b ξ η) v (.inr j):=(mem_filter.mp hj).2
  obtain ⟨low,high⟩:=exterior_from_shape na nb x y X Z ξ η s scale sn nz NX NZ v nv
  obtain ⟨balanced,det⟩:=original_balanced_radial_cluster k hk na nb nt t ht x y X Z ξ η s L U S
    (scale.mono (fun _ H=>⟨fun i _=>H.1 i,fun j _=>H.2 j⟩)) sn radial
    (fun i _=>NX i) (fun j _=>NZ j)
    (fun i hi=>nonzero_along_singular_path na nb ξ η (LM i hi) nv)
    (fun j hj=>nonzero_along_singular_path na nb ξ η (UM j hj) nv) low high
  have pos:0<U.card:=by
    rcases v with i|j
    · rw [←balanced];exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
    · exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
  obtain ⟨root,hr⟩:=card_pos.mp (by simpa only [balanced] using pos : 0<L.card)
  have rev:Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) v:=
    reverse_singular_path a b ξ η (LM root hr)
  obtain ⟨n,H⟩:=balanced_pole_graph_requires_resonance na nb k ξ η root
    (nonzero_along_singular_path na nb ξ η (LM root hr) nv) L U balanced
    (fun i hi=>rev.trans (LM i hi)) (fun j hj=>rev.trans (UM j hj)) det
  exact ⟨U.card,pos,card_le_univ _,n,H⟩

#print axioms normalized_escaping_family_forced_resonance
end AdS4CFT3.Twisted.CyclicSector.Star

