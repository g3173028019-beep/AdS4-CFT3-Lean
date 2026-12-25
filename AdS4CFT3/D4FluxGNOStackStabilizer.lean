import AdS4CFT3.D4MixedBlockLayout
import AdS4CFT3.D4FluxOccupiedLineCharacter

/-! # Full compact stabilizer of an arbitrary finite degenerate GNO flux

The repeated eigenvalues of the actual diagonal magnetic endomorphism
leave nonabelian unitary groups, not just independent Cartan phases.
With an explicit labeling of the multiplicities, commutation with the
flux is equivalent to a unique assembled tuple of block unitaries.
This is a classification inside the actual global U(N), not a
postulate about a putative unbroken product. -/
noncomputable section
namespace AdS4CFT3.D4FluxGNOStackStabilizer
open Matrix
open ABJM (UN ColorMatrix)
open D4MixedBlockLayout (Layout Slots join restrictMat)
abbrev Groups {N:ℕ} (P:Layout N):=(c:Fin P.count)→UN (P.rank c)
def tag {N:ℕ} (P:Layout N) (m:Fin P.count→ℤ) (i:Fin N):ℂ:=(m (P.index.symm i).1:ℤ)
def flux {N:ℕ} (P:Layout N) (m:Fin P.count→ℤ):ColorMatrix N:=diagonal (tag P m)
def Preserves {N:ℕ} (P:Layout N) (m:Fin P.count→ℤ) (U:UN N):Prop:=U.val*flux P m=flux P m*U.val
def supported {N:ℕ} (P:Layout N) (X:ColorMatrix N):Prop:=
  ∀c b:Fin P.count,c≠b→∀(i:Fin (P.rank c))(j:Fin (P.rank b)),X (P.index ⟨c,i⟩) (P.index ⟨b,j⟩)=0
theorem tag_block {N:ℕ} (P:Layout N) (m:Fin P.count→ℤ) (c:Fin P.count) (i:Fin (P.rank c)):
    tag P m (P.index ⟨c,i⟩)=(m c:ℂ):=by simp [tag]
theorem commutes {N:ℕ} (P:Layout N) {m:Fin P.count→ℤ} (inj:Function.Injective m) (X:ColorMatrix N) :
    X*flux P m=flux P m*X ↔ supported P X := by
  constructor
  · intro e c b ne i j
    have u:=congrArg (fun Y:ColorMatrix N=>Y (P.index ⟨c,i⟩) (P.index ⟨b,j⟩)) e
    simp only [flux,Matrix.mul_diagonal,Matrix.diagonal_mul,tag_block] at u
    have d:(m b:ℂ)≠(m c:ℂ):=by exact_mod_cast (fun t=>ne (inj t).symm : m b≠m c)
    have v:X (P.index ⟨c,i⟩) (P.index ⟨b,j⟩)*((m b:ℂ)-(m c:ℂ))=0:=by linear_combination u
    exact (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr d)
  · intro s;ext i j
    obtain ⟨⟨a,i⟩,rfl⟩:=P.index.surjective i
    obtain ⟨⟨b,j⟩,rfl⟩:=P.index.surjective j
    simp only [flux,Matrix.mul_diagonal,Matrix.diagonal_mul,tag_block]
    by_cases e:a=b
    · subst b;ring
    · rw [s _ _ e];simp
theorem support_join {N:ℕ} (P:Layout N) (A:Slots P):supported P (join P A):=
  fun _ _ ne i j=>D4MixedBlockLayout.outer P A ne i j
theorem rebuild {N:ℕ} (P:Layout N) {X:ColorMatrix N} (s:supported P X) :
    join P (fun c=>restrictMat P c X)=X := by
  ext i j
  obtain ⟨⟨a,i⟩,rfl⟩:=P.index.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩:=P.index.surjective j
  by_cases e:a=b
  · subst b;rw [D4MixedBlockLayout.inner];rfl
  · rw [D4MixedBlockLayout.outer _ _ e,s _ _ e]
def assembled {N:ℕ} (P:Layout N) (U:Groups P):UN N:=by
  let A:Slots P:=fun c=>(U c).val
  refine ⟨join P A,?_⟩
  have left:star A*A=1:=by funext c;exact (U c).property.1
  have right:A*star A=1:=by funext c;exact (U c).property.2
  constructor
  · rw [←D4MixedBlockLayout.adj,←map_mul,left,map_one]
  · rw [←D4MixedBlockLayout.adj,←map_mul,right,map_one]
theorem assembled_injective {N:ℕ} (P:Layout N):Function.Injective (assembled P) := by
  intro U V e
  have H:=congrArg Subtype.val e
  have p:(fun c=>(U c).val)=(fun c=>(V c).val):=D4MixedBlockLayout.faithful P H
  funext c;exact Subtype.ext (congrFun p c)
theorem decompose {N:ℕ} (P:Layout N) {m:Fin P.count→ℤ} (inj:Function.Injective m) (U:UN N) :
    Preserves P m U ↔ ∃!V:Groups P,assembled P V=U := by
  constructor
  · intro e
    let A:Slots P:=fun c=>restrictMat P c U.val
    have eq:join P A=U.val:=rebuild P ((commutes P inj _).mp e)
    have left:star A*A=1:=by
      apply D4MixedBlockLayout.faithful P;rw [map_mul,map_one,D4MixedBlockLayout.adj,eq];exact U.property.1
    have right:A*star A=1:=by
      apply D4MixedBlockLayout.faithful P;rw [map_mul,map_one,D4MixedBlockLayout.adj,eq];exact U.property.2
    let V:Groups P:=fun c=>⟨A c,⟨congrFun left c,congrFun right c⟩⟩
    have v:assembled P V=U:=Subtype.ext eq
    exact ⟨V,v,fun Y hy=>assembled_injective P (hy.trans v.symm)⟩
  · rintro ⟨V,rfl,_⟩;exact (commutes P inj _).mpr (support_join P _)
end AdS4CFT3.D4FluxGNOStackStabilizer
#print axioms AdS4CFT3.D4FluxGNOStackStabilizer.decompose
