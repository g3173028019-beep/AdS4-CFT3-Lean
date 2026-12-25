import AdS4CFT3.TwistedABJMForestIncidence
/-! # Exact finite pair-product compression by injective incidence
For any bipartite edge family whose edge-to-pair map is injective,
the product over all pairs at one vertex with unit nonedges equals
the product of the incident edge factors. This algebra controls
the entire original Bethe row without omitting a single pair. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset

variable {L U E:Type*}[Fintype L][Fintype U][Fintype E][DecidableEq L][DecidableEq U]
variable (l:E→L)(u:E→U)
def incidentAt (i:L)(j:U):Prop:=∃e:E,l e=i∧u e=j

def compressedPair (f:E→ℂ)(i:L)(j:U):ℂ:=
  if H:incidentAt l u i j then f (Classical.choose H) else 1

theorem compressedPair_on_edge (inj:Function.Injective (fun e:E=>(l e,u e)))
    (f:E→ℂ)(e:E):compressedPair l u f (l e) (u e)=f e:=by
  have H:incidentAt l u (l e) (u e):=⟨e,rfl,rfl⟩
  unfold compressedPair
  rw [dif_pos H]
  have Z:=Classical.choose_spec H
  rw [inj (Prod.ext Z.1 Z.2)]

theorem compressedPair_off_edge (f:E→ℂ)(i:L)(j:U)(H:¬incidentAt l u i j):
    compressedPair l u f i j=1:=by simp [compressedPair,H]

/-- The lower row is exactly the incident-edge product. No
nonincident pair is discarded except by its proven unit value. -/
theorem compressed_lower_row (inj:Function.Injective (fun e:E=>(l e,u e)))
    (f:E→ℂ)(i:L):
    (∏j:U,compressedPair l u f i j)=∏e:E,if l e=i then f e else 1:=by
  classical
  let T:Finset E:=univ.filter (fun e=>l e=i)
  let V:Finset U:=univ.filter (incidentAt l u i)
  have H:(∏j:U,compressedPair l u f i j)=∏j∈V,compressedPair l u f i j:=by
    symm;apply prod_subset (filter_subset _ _)
    intro j hj h
    have Z:¬incidentAt l u i j:=by intro E;apply h;exact mem_filter.mpr ⟨hj,E⟩
    exact compressedPair_off_edge l u f i j Z
  rw [H,←prod_filter]
  symm
  change (∏e∈T,f e)=∏j∈V,compressedPair l u f i j
  refine prod_bij (fun e _=>u e) ?_ ?_ ?_ ?_
  · intro e he
    have E: l e=i:=(mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,⟨e,E,rfl⟩⟩
  · intro e he e' he' H
    exact inj (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) H)
  · intro j hj
    obtain ⟨e,el,eu⟩:=(mem_filter.mp hj).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,el⟩,eu⟩
  · intro e he
    have E: l e=i:=(mem_filter.mp he).2
    rw [←E,compressedPair_on_edge l u inj]

/-- The upper row uses the identical physical pair product, with
the opposite fixed node; it is not an independent sign choice. -/
theorem compressed_upper_row (inj:Function.Injective (fun e:E=>(l e,u e)))
    (f:E→ℂ)(j:U):
    (∏i:L,compressedPair l u f i j)=∏e:E,if u e=j then f e else 1:=by
  classical
  let T:Finset E:=univ.filter (fun e=>u e=j)
  let V:Finset L:=univ.filter (fun i=>incidentAt l u i j)
  have H:(∏i:L,compressedPair l u f i j)=∏i∈V,compressedPair l u f i j:=by
    symm;apply prod_subset (filter_subset _ _)
    intro i hi h
    have Z:¬incidentAt l u i j:=by intro E;apply h;exact mem_filter.mpr ⟨hi,E⟩
    exact compressedPair_off_edge l u f i j Z
  rw [H,←prod_filter]
  symm
  change (∏e∈T,f e)=∏i∈V,compressedPair l u f i j
  refine prod_bij (fun e _=>l e) ?_ ?_ ?_ ?_
  · intro e he
    have E:u e=j:=(mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,⟨e,rfl,E⟩⟩
  · intro e he e' he' H
    exact inj (Prod.ext H ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm))
  · intro i hi
    obtain ⟨e,el,eu⟩:=(mem_filter.mp hi).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,eu⟩,el⟩
  · intro e he
    have E:u e=j:=(mem_filter.mp he).2
    rw [←E,compressedPair_on_edge l u inj]

#print axioms compressed_lower_row
#print axioms compressed_upper_row
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

