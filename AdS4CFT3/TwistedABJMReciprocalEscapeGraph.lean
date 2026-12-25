import AdS4CFT3.TwistedABJMConnectedEscapeExclusion
/-! # Zero-holonomy escape from compact inverse spectra
Normalizing the inverse roots picks out the smallest physical radial
scale. A zero inverse-coordinate limit labels a root *outside* this
scale, so the exterior ratios must be handled in the inverse chart,
not assumed to have finite direct shapes. The same true clustered
CS conservation and pole graph then impose the resonance condition. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

private theorem inverse_ratio_normalization {s x y X Z:ι→ℂ}
    (scale:∀ᶠq in F,x q=s q*(X q)⁻¹ ∧ y q=s q*(Z q)⁻¹)(sn:∀ᶠq in F,s q≠0):
    (fun q=>y q/x q)=ᶠ[F](fun q=>X q/Z q):=by
  filter_upwards [scale,sn] with q h nz
  rw [h.1,h.2,mul_div_mul_left _ _ nz,inv_div_inv]

private theorem nonzero_component_vertex {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ){v w:J⊕J}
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

private theorem reverse_path_of_zero_component (a b:ℂ)(ξ η:J→ℂ){v w:J⊕J}
    (H:Relation.ReflTransGen (collisionStep a b ξ η) v w):
    Relation.ReflTransGen (collisionStep a b ξ η) w v:=by
  induction H with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ e ih=>exact (Relation.ReflTransGen.single (collision_edges_symmetric a b ξ η e)).trans ih

theorem inverse_normalized_zero_family_forced_resonance (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y X Z:ι→J→ℂ)(χ ψ:J→ℂ)(s:ι→ℂ)
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (scale:∀ᶠq in F,(∀i,x q i=s q*(X q i)⁻¹) ∧ (∀j,y q j=s q*(Z q j)⁻¹))
    (sn:∀ᶠq in F,s q≠0)(nz:∀ᶠq in F,(∀i,x q i≠0) ∧ ∀j,y q j≠0)
    (radial:Tendsto s F (𝓝 0))
    (NX:∀i,Tendsto (fun q=>X q i) F (𝓝 (χ i)))(NZ:∀j,Tendsto (fun q=>Z q j) F (𝓝 (ψ j)))
    (v:J⊕J)(nv:Sum.elim χ ψ v≠0):
    ∃m:ℕ,0<m ∧ m≤Fintype.card J ∧ ∃n:ℤ,τ^m*b^(k*m)*(a/b)^(n*(k:ℤ))=1:=by
  let ξ(i:J):ℂ:=(χ i)⁻¹
  let η(j:J):ℂ:=(ψ j)⁻¹
  have nv':Sum.elim ξ η v≠0:=by cases v <;>exact inv_ne_zero nv
  let L:Finset J:=univ.filter (fun i=>Relation.ReflTransGen (collisionStep a b ξ η) v (.inl i))
  let U:Finset J:=univ.filter (fun j=>Relation.ReflTransGen (collisionStep a b ξ η) v (.inr j))
  have LM(i:J)(hi:i∈L):Relation.ReflTransGen (collisionStep a b ξ η) v (.inl i):=(mem_filter.mp hi).2
  have UM(j:J)(hj:j∈U):Relation.ReflTransGen (collisionStep a b ξ η) v (.inr j):=(mem_filter.mp hj).2
  have nonX(i:J)(hi:i∈L):ξ i≠0:=nonzero_component_vertex na nb ξ η (LM i hi) nv'
  have nonZ(j:J)(hj:j∈U):η j≠0:=nonzero_component_vertex na nb ξ η (UM j hj) nv'
  have chi(i:J)(hi:i∈L):χ i≠0:=by intro e;apply nonX i hi;simp [ξ,e]
  have psi(j:J)(hj:j∈U):ψ j≠0:=by intro e;apply nonZ j hj;simp [η,e]
  have eq(i j:J):(fun q=>y q j/x q i)=ᶠ[F](fun q=>X q i/Z q j):=
    inverse_ratio_normalization (scale.mono (fun _ H=>⟨H.1 i,H.2 j⟩)) sn
  have rew(i j:J):χ i/ψ j=η j/ξ i:=by unfold ξ η;rw [inv_div_inv]
  have low:∀i∈L,∀j∈univ\U,NoncollisionBoundary a b F (fun q=>y q j/x q i):=by
    intro i hi j hj
    by_cases p:ψ j=0
    · apply Or.inr
      have T:Tendsto (fun q=>Z q j/X q i) F (𝓝 0):=by
        have T:=(NZ j).div (NX i) (chi i hi)
        rw [p,zero_div] at T;exact T.congr' (.of_forall (fun _=>rfl))
      refine ⟨T.congr' ?_,nz.mono (fun _ H=>div_ne_zero (H.2 j) (H.1 i))⟩
      filter_upwards [eq i j] with q h;rw [h,inv_div]
    · have notedge:¬(η j=a*ξ i ∨ η j=b*ξ i):=by
        intro e;apply (mem_sdiff.mp hj).2;exact mem_filter.mpr ⟨mem_univ _,(LM i hi).tail e⟩
      refine Or.inl ⟨χ i/ψ j,?_,?_,((NX i).div (NZ j) p).congr' (eq i j).symm⟩
      · intro e;apply notedge;exact Or.inl ((div_eq_iff (nonX i hi)).mp ((rew i j).symm.trans e))
      · intro e;apply notedge;exact Or.inr ((div_eq_iff (nonX i hi)).mp ((rew i j).symm.trans e))
  have high:∀j∈U,∀i∈univ\L,NoncollisionBoundary a b F (fun q=>y q j/x q i):=by
    intro j hj i hi
    by_cases p:χ i=0
    · refine Or.inl ⟨0,na.symm,nb.symm,?_⟩
      have T:=(NX i).div (NZ j) (psi j hj)
      rw [p,zero_div] at T;exact T.congr' (eq i j).symm
    · have notedge:¬(η j=a*ξ i ∨ η j=b*ξ i):=by
        intro e;apply (mem_sdiff.mp hi).2;exact mem_filter.mpr ⟨mem_univ _,(UM j hj).tail e⟩
      have nξ:ξ i≠0:=inv_ne_zero p
      refine Or.inl ⟨χ i/ψ j,?_,?_,((NX i).div (NZ j) (psi j hj)).congr' (eq i j).symm⟩
      · intro e;exact notedge (Or.inl ((div_eq_iff nξ).mp ((rew i j).symm.trans e)))
      · intro e;exact notedge (Or.inr ((div_eq_iff nξ).mp ((rew i j).symm.trans e)))
  obtain ⟨balanced,det⟩:=original_balanced_radial_cluster k hk na nb nt t ht x y
    (fun q i=>(X q i)⁻¹) (fun q j=>(Z q j)⁻¹) ξ η s L U S
    (scale.mono (fun _ H=>⟨fun i _=>H.1 i,fun j _=>H.2 j⟩)) sn (Or.inl radial)
    (fun i hi=>(NX i).inv₀ (chi i hi)) (fun j hj=>(NZ j).inv₀ (psi j hj)) nonX nonZ low high
  have pos:0<U.card:=by
    rcases v with i|j
    · rw [←balanced];exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
    · exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
  obtain ⟨root,hr⟩:=card_pos.mp (by simpa only [balanced] using pos : 0<L.card)
  have rev:Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) v:=
    reverse_path_of_zero_component a b ξ η (LM root hr)
  obtain ⟨n,H⟩:=balanced_pole_graph_requires_resonance na nb k ξ η root (nonX root hr) L U balanced
    (fun i hi=>rev.trans (LM i hi)) (fun j hj=>rev.trans (UM j hj)) det
  exact ⟨U.card,pos,card_le_univ _,n,H⟩

#print axioms inverse_normalized_zero_family_forced_resonance
end AdS4CFT3.Twisted.CyclicSector.Star

