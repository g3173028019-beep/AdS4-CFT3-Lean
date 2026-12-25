import AdS4CFT3.D4FluxGNOStackStabilizer
import AdS4CFT3.D4FluxAllRankSignedIndexGround
import Mathlib.Data.Fintype.EquivFin

/-! # Actual GNO cocharacters determine the color-stack layout

Earlier compact-centralizer results accepted a color decomposition
and distinct labels. Here they are constructed for any integer
cocharacter of U(N): one block for each attained value, rank equal
to its actual fiber cardinality. Thus neither an ordered spectrum
nor a guessed multiplicity partition is needed. All ranks are
nonzero for occupied blocks, even with repeated or negative flux,
and both total rank and absolute magnetic norm are recovered. -/
noncomputable section
namespace AdS4CFT3.D4FluxCanonicalOccupiedLayout
open Matrix
open D4MixedBlockLayout (Layout)
open D4FluxGNOStackStabilizer (flux tag Groups assembled decompose Preserves)
open D4FluxAllRankSignedIndexGround (Flux)
def values {N:ℕ} (m:Flux N):Finset ℤ:=Finset.univ.image m
abbrev Value {N:ℕ} (m:Flux N):=↥(values m)
def position {N:ℕ} (m:Flux N) (i:Fin N):Value m:=⟨m i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
def count {N:ℕ} (m:Flux N):ℕ:=Fintype.card (Value m)
def locate {N:ℕ} (m:Flux N) (i:Fin N):Fin (count m):=Fintype.equivFin (Value m) (position m i)
def name {N:ℕ} (m:Flux N) (c:Fin (count m)):ℤ:=((Fintype.equivFin (Value m)).symm c).val
theorem read_color {N:ℕ} (m:Flux N) (i:Fin N):name m (locate m i)=m i := by simp [name,locate,position]
theorem distinct {N:ℕ} (m:Flux N):Function.Injective (name m) := by
  intro a b e;apply (Fintype.equivFin (Value m)).symm.injective;exact Subtype.ext e
theorem realized {N:ℕ} (m:Flux N):Function.Surjective (locate m) := by
  intro c
  obtain ⟨i,_,e⟩:=Finset.mem_image.mp ((Fintype.equivFin (Value m)).symm c).property
  exact ⟨i,distinct m ((read_color m i).trans e)⟩
abbrev Fiber {N:ℕ} (m:Flux N) (c:Fin (count m)):= {i:Fin N // locate m i=c}
def multiplicity {N:ℕ} (m:Flux N) (c:Fin (count m)):ℕ:=Fintype.card (Fiber m c)
theorem occupied {N:ℕ} (m:Flux N) (c:Fin (count m)):0<multiplicity m c := by
  obtain ⟨i,e⟩:=realized m c;exact Fintype.card_pos_iff.mpr ⟨⟨i,e⟩⟩
theorem true_rank {N:ℕ} (m:Flux N) (c:Fin (count m)):
    multiplicity m c=Fintype.card {i:Fin N//m i=name m c} := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun i=>⟨fun h=>(read_color m i).symm.trans (congrArg (name m) h),
    fun e=>distinct m ((read_color m i).trans e)⟩)
@[reducible] def layout {N:ℕ} (m:Flux N):Layout N where
  count:=count m
  rank:=multiplicity m
  index:=(Equiv.sigmaCongrRight (fun c=>(Fintype.equivFin (Fiber m c)).symm)).trans (Equiv.sigmaFiberEquiv (locate m))
theorem from_fiber {N:ℕ} (m:Flux N) (c:Fin (count m)) (i:Fin (multiplicity m c)):
    locate m ((layout m).index ⟨c,i⟩)=c:=((Fintype.equivFin (Fiber m c)).symm i).property
theorem entry_charge {N:ℕ} (m:Flux N) (c:Fin (count m)) (i:Fin (multiplicity m c)):
    m ((layout m).index ⟨c,i⟩)=name m c:=(read_color m _).symm.trans (congrArg (name m) (from_fiber m c i))
theorem exact_flux {N:ℕ} (m:Flux N):flux (layout m) (name m)=diagonal (fun i=>(m i:ℂ)) := by
  unfold flux;congr 1;funext i
  obtain ⟨⟨c,j⟩,rfl⟩:=(layout m).index.surjective i
  rw [D4FluxGNOStackStabilizer.tag_block,entry_charge m c j]
theorem centralizer {N:ℕ} (m:Flux N) (U:ABJM.UN N):
    U.val*diagonal (fun i=>(m i:ℂ))=diagonal (fun i=>(m i:ℂ))*U.val ↔ ∃!V:Groups (layout m),assembled (layout m) V=U := by
  rw [←exact_flux];exact decompose (layout m) (distinct m) U
theorem sum_over_values {N:ℕ} (m:Flux N) (f:ℤ→ℤ):
    (∑i,f (m i))=∑c,(multiplicity m c:ℤ)*f (name m c) := by
  rw [←Equiv.sum_comp (layout m).index (fun i=>f (m i)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro c _
  change (∑i:Fin (multiplicity m c),f (m ((layout m).index ⟨c,i⟩)))=_
  simp only [entry_charge,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem ranks_sum {N:ℕ} (m:Flux N):(∑c,multiplicity m c)=N := by
  have e:=sum_over_values m (fun _=>1);simp at e;exact_mod_cast e.symm
end AdS4CFT3.D4FluxCanonicalOccupiedLayout
#print axioms AdS4CFT3.D4FluxCanonicalOccupiedLayout.centralizer
#print axioms AdS4CFT3.D4FluxCanonicalOccupiedLayout.sum_over_values
