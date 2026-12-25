import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-!
# Crowding in ordered marked radial samples

Mark an arbitrary subset of an ordered radial sample. A marked site
has another marked site within a radial threshold iff it is incident
to a short bond *consecutive in the marked subset*. There may be
arbitrarily many unmarked indices in between. Thus exact crowding
incidence needs only a single ordered scan of each marked set.
-/
noncomputable section
namespace AdS4CFT3.Twisted.MarkedNeighbors
open Finset
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def nextIn (s : Finset ι) (i j : ι) : Prop :=
  i∈s ∧ j∈s ∧ i<j ∧ ∀ k∈s,i<k → j≤k

def shortBonds (s : Finset ι) (r : ι→ℝ) (ε : ℝ) : Finset (ι×ι) := by
  classical
  exact (s×ˢs).filter fun p=>nextIn s p.1 p.2 ∧ |r p.2-r p.1|<ε

def nearSites (s : Finset ι) (r : ι→ℝ) (ε : ℝ) : Finset ι := by
  classical
  exact s.filter (fun i=>∃ j∈s,i≠j ∧ |r j-r i|<ε)

def endpoints (edges : Finset (ι×ι)) : Finset ι :=
  edges.image Prod.fst ∪ edges.image Prod.snd

theorem mem_short {s : Finset ι} {r : ι→ℝ} {ε : ℝ} {i j : ι} :
    (i,j)∈shortBonds s r ε ↔ nextIn s i j ∧ |r j-r i|<ε := by
  classical
  simp only [shortBonds,mem_filter,mem_product]
  exact ⟨And.right,fun h=>⟨⟨h.1.1,h.1.2.1⟩,h⟩⟩

theorem mem_near {s : Finset ι} {r : ι→ℝ} {ε : ℝ} {i : ι} :
    i∈nearSites s r ε ↔ i∈s ∧ ∃ j∈s,i≠j ∧ |r j-r i|<ε := by
  classical
  simp [nearSites]

theorem forward_bond {s : Finset ι} {r : ι→ℝ} (order : Antitone r) {ε : ℝ}
    {i j : ι} (hi : i∈s) (hj : j∈s) (ij : i<j) (close : |r j-r i|<ε) :
    ∃ k,(i,k)∈shortBonds s r ε := by
  let future := s.filter (i<·)
  have has : j∈future := mem_filter.mpr ⟨hj,ij⟩
  have ne : future.Nonempty := ⟨j,has⟩
  let k := future.min' ne
  have km := mem_filter.mp (show k∈future from min'_mem _ ne)
  have kj : k≤j := min'_le _ j has
  have tight : |r k-r i|≤|r j-r i| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (order km.2.le)),abs_of_nonpos (sub_nonpos.mpr (order ij.le))]
    linarith only [order kj]
  exact ⟨k,mem_short.mpr ⟨⟨hi,km.1,km.2,fun a ha ia=>min'_le _ a (mem_filter.mpr ⟨ha,ia⟩)⟩,
    tight.trans_lt close⟩⟩

theorem backward_bond {s : Finset ι} {r : ι→ℝ} (order : Antitone r) {ε : ℝ}
    {i j : ι} (hi : i∈s) (hj : j∈s) (ji : j<i) (close : |r j-r i|<ε) :
    ∃ k,(k,i)∈shortBonds s r ε := by
  let past := s.filter (·<i)
  have has : j∈past := mem_filter.mpr ⟨hj,ji⟩
  have ne : past.Nonempty := ⟨j,has⟩
  let k := past.max' ne
  have km := mem_filter.mp (show k∈past from max'_mem _ ne)
  have jk : j≤k := le_max' _ j has
  have tight : |r i-r k|≤|r j-r i| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (order km.2.le)),abs_of_nonneg (sub_nonneg.mpr (order ji.le))]
    linarith only [order jk]
  refine ⟨k,mem_short.mpr ⟨⟨km.1,hi,km.2,?_⟩,tight.trans_lt close⟩⟩
  intro a ha ka
  by_contra! ai
  exact ka.not_ge (le_max' _ a (mem_filter.mpr ⟨ha,ai⟩))

theorem near_iff_incident {s : Finset ι} {r : ι→ℝ} (order : Antitone r) {ε : ℝ} {i : ι} :
    i∈nearSites s r ε ↔ i∈endpoints (shortBonds s r ε) := by
  constructor
  · intro h
    obtain ⟨hi,j,hj,d,close⟩ := mem_near.mp h
    rcases lt_or_gt_of_ne d with ij|ji
    · obtain ⟨k,b⟩ := forward_bond order hi hj ij close
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(i,k),b,rfl⟩))
    · obtain ⟨k,b⟩ := backward_bond order hi hj ji close
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(k,i),b,rfl⟩))
  · intro h
    rcases mem_union.mp h with l|u
    · obtain ⟨⟨a,b⟩,short,rfl⟩ := mem_image.mp l
      obtain ⟨⟨ha,hb,ab,_⟩,close⟩ := mem_short.mp short
      exact mem_near.mpr ⟨ha,b,hb,ab.ne,close⟩
    · obtain ⟨⟨a,b⟩,short,rfl⟩ := mem_image.mp u
      obtain ⟨⟨ha,hb,ab,_⟩,close⟩ := mem_short.mp short
      exact mem_near.mpr ⟨hb,a,ha,ab.ne',by rwa [abs_sub_comm]⟩

theorem near_card_upper {s : Finset ι} {r : ι→ℝ} (order : Antitone r) (ε : ℝ) :
    (nearSites s r ε).card≤2*(shortBonds s r ε).card := by
  have e : nearSites s r ε=endpoints (shortBonds s r ε) := Finset.ext (fun _=>near_iff_incident order)
  rw [e,endpoints,two_mul]
  exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

theorem short_left_unique {s : Finset ι} {r : ι→ℝ} {ε : ℝ} :
    Set.InjOn Prod.fst (↑(shortBonds s r ε) : Set (ι×ι)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
  change a=c at eq
  subst c
  have hb := (mem_short.mp h).1
  have hd := (mem_short.mp k).1
  exact Prod.ext rfl (le_antisymm (hb.2.2.2 d hd.2.1 hd.2.2.1) (hd.2.2.2 b hb.2.1 hb.2.2.1))

theorem near_card_lower {s : Finset ι} {r : ι→ℝ} (order : Antitone r) (ε : ℝ) :
    (shortBonds s r ε).card≤(nearSites s r ε).card := by
  rw [←card_image_of_injOn (f:=Prod.fst) short_left_unique]
  apply card_le_card
  intro i hi
  exact (near_iff_incident order).mpr (mem_union.mpr (Or.inl hi))

#print axioms near_iff_incident
#print axioms near_card_lower
end AdS4CFT3.Twisted.MarkedNeighbors
