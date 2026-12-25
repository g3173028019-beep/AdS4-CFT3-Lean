import AdS4CFT3.D4FluxDisjointResidualColorBlocks
import AdS4CFT3.D4FluxIndexWeylChamberIntegral

/-! # Only boundedly many colors can be magnetically occupied at fixed index degree

Compact scalar/vector Gauss projection bounded the l¹ magnetic
norm. This turns that bound into an explicit Weyl-compatible
finite-rank compression: select d slots containing all occupied
colors, extend their enumeration across the complementary zero
slots to an actual permutation, and realize the original matched
cocharacter as a padded d-color vector up to that Weyl relabel.
In particular at degree two and k=1 every matched flux embeds
in rank two even if the total number of colors is arbitrarily
large. No rank reduction of the unprojected excited determinant
is inferred from this combinatorial operation alone. -/
noncomputable section
namespace AdS4CFT3.D4FluxMagneticColorCompression
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxDisjointResidualColorBlocks (join l r left_flux right_flux)
open D4FluxIndexWeylRelabel (Weyl)
def occupied {n:ℕ} (m:Flux n):Finset (Fin n):=Finset.univ.filter fun i=>m i≠0
theorem membership {n:ℕ} (m:Flux n) (i:Fin n):i∈occupied m ↔m i≠0:=by simp [occupied]
theorem support_bound {n:ℕ} (m:Flux n):((occupied m).card:ℤ)≤size m := by
  classical
  calc
    ((occupied m).card:ℤ)=∑_i∈occupied m,(1:ℤ):=by simp
    _≤∑i∈occupied m,|m i|:=by apply Finset.sum_le_sum;intro i h;have e:=abs_pos.mpr ((membership m i).1 h);omega
    _≤∑i,|m i|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>abs_nonneg (m i))
theorem window {n:ℕ} (D k:ℕ) [NeZero k] (m:Flux n) (a b:ℂ) (H:D4FluxCompleteIndexFiniteSum.atDegree D k m m a b≠0):
    k*(occupied m).card≤D := by
  have E:=D4FluxIndexPerturbativeWindow.matched_cost D k m a b H
  exact_mod_cast (mul_le_mul_of_nonneg_left (support_bound m) (Nat.cast_nonneg k:0≤(k:ℤ))).trans E
def permutation {n t:ℕ} (A:Finset (Fin (n+t))) (L:Fin n≃{i//i∈A}) (R:Fin t≃{i//i∉A}):Weyl (n+t):=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i=>i∈A)))
theorem slots {n t:ℕ} (m:Flux (n+t)) (A:Finset (Fin (n+t))) (B:occupied m⊆A) (S:A.card=n):
    ∃p:Weyl (n+t),∃u:Flux n,m ∘ p=join u (0:Flux t) ∧ (∀i,p (l t i)∈A) := by
  classical
  have C:Fintype.card {i//i∈A}=n:=by simpa using S
  have E:Fintype.card {i:Fin (n+t)//i∉A}=t:=by rw [Fintype.card_subtype_compl,C,Fintype.card_fin];omega
  let L:Fin n≃{i:Fin (n+t)//i∈A}:=(Fintype.equivFinOfCardEq C).symm
  let R:Fin t≃{i:Fin (n+t)//i∉A}:=(Fintype.equivFinOfCardEq E).symm
  let p:=permutation A L R
  let u:=fun j:Fin n=>m (L j).val
  have left (i:Fin n):p (l t i)=(L i).val:=by simp [p,permutation,l]
  have right (i:Fin t):p (r n i)=(R i).val:=by simp [p,permutation,r]
  refine ⟨p,u,?_,fun i=>left i ▸ (L i).property⟩
  funext i;obtain ⟨c,rfl⟩:=finSumFinEquiv.surjective i;rcases c with j|j
  · change m (p (l t j))=join u 0 (l t j);rw [left,left_flux]
  · change m (p (r n j))=join u 0 (r n j);rw [right,right_flux]
    by_contra ne;exact (R j).property (B ((membership m _).2 ne))
theorem compress {n t:ℕ} (m:Flux (n+t)) (H:(occupied m).card≤n):
    ∃p:Weyl (n+t),∃u:Flux n,m ∘ p=join u (0:Flux t) := by
  obtain ⟨A,B,_,S⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ (occupied m)) H (by simp)
  obtain ⟨p,u,e,_⟩:=slots m A B S;exact ⟨p,u,e⟩
theorem erase_all_zero {n t:ℕ} (m:Flux (n+t)) (H:(occupied m).card=n):
    ∃p:Weyl (n+t),∃u:Flux n,m ∘ p=join u (0:Flux t) ∧ ∀i,u i≠0 := by
  obtain ⟨p,u,e,h⟩:=slots m (occupied m) (by rfl) H
  refine ⟨p,u,e,?_⟩;intro i;have E:=congrFun e (l t i);change m (p (l t i))=join u 0 (l t i) at E
  rw [left_flux] at E;rw [←E];exact (membership m _).mp (h i)
theorem two_colors {t:ℕ} (m:Flux (2+t)) (a b:ℂ) (H:D4FluxCompleteIndexFiniteSum.atDegree 2 1 m m a b≠0):
    ∃p:Weyl (2+t),∃u:Flux 2,m ∘ p=join u (0:Flux t):=
  compress m (by simpa using window 2 1 m a b H)
end AdS4CFT3.D4FluxMagneticColorCompression
#print axioms AdS4CFT3.D4FluxMagneticColorCompression.two_colors
