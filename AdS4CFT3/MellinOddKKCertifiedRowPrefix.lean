import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Radially ordered certification of a physical spin/radial diagonal

A primary only depends on lower radial levels (and on earlier spins at
the same level). A partially reconstructed high-spin diagonal therefore
already determines actual CFT observables. There is no need to postpone
a small-spin-gap-independent result until the last, expensive scalar
descendant subtraction on the diagonal has been completed.
-/
namespace AdS4CFT3.MellinOddKKCertifiedRowPrefix
open MellinOddKKHigherRowCertificate (trial Replays)
open MellinOddKKTriangularReplay (cell addTerms_fin)
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)
open MellinChargeGermCertificate (Entry)

def meshPoint (g:ℚ→ℕ→ℕ→ℚ) (q l k:ℕ):Prop:=trial (g ((k:ℚ)+2)) (k+2) q l=g ((k:ℚ)+2) q l
instance (g:ℚ→ℕ→ℕ→ℚ) (q l k:ℕ):Decidable (meshPoint g q l k):=inferInstanceAs (Decidable (_=_))
def interval (g:ℚ→ℕ→ℕ→ℚ) (q l s n:ℕ):Prop:=∀i:Fin n,meshPoint g q l (s+i.val)
instance (g:ℚ→ℕ→ℕ→ℚ) (q l s n:ℕ):Decidable (interval g q l s n):=inferInstanceAs (Decidable (∀_i:Fin n,_))

theorem concatenate {g:ℚ→ℕ→ℕ→ℚ} {q l s a b:ℕ}
    (left:interval g q l s a) (right:interval g q l (s+a) b):interval g q l s (a+b) := by
  intro i;by_cases h:i.val<a
  · exact left ⟨i,h⟩
  · have e:s+a+(i.val-a)=s+i.val:=by omega
    exact e ▸ right ⟨i.val-a,by have:=i.isLt;omega⟩

theorem to_replays {g:ℚ→ℕ→ℕ→ℚ} {q l n:ℕ} (z:interval g q l 0 n):Replays g q l n:=by
  intro i
  have E:=z i;change meshPoint g q l (0+i.val) at E
  rw [zero_add] at E;exact E

theorem prefix_replay (p:ℚ) (D R:ℕ) (g:ℕ→ℕ→ℚ)
    (rule:∀q l,q+l≤D→q≤R→cell p g q l=g q l):
    ∀q l,q+l≤D→q≤R→spectrum p q l=g q l := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q iq=>
    intro l
    induction l using Nat.strong_induction_on with
    | ind l il=>
      intro inside radial
      rw [←rule q l inside radial,MellinOddKKChargeReadout.spectrum,cell]
      simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
      have low (i:Fin q) (j:Fin (l+(q-i.val)+1)):spectrum p i j=g i j:=
        iq i i.isLt j (by have:=i.isLt;have:=j.isLt;omega) (by have:=i.isLt;omega)
      have spin (j:Fin l):spectrum p q j=g q j:=il j j.isLt (by have:=j.isLt;omega) radial
      simp only [low,spin]

theorem step (p:ℚ) (D R:ℕ) (prev g:ℕ→ℕ→ℚ)
    (old:∀i j,i+j≤D→cell p prev i j=prev i j)
    (common:∀i j,i+j≤D→g i j=prev i j)
    (diagonal:∀i j,i+j=D+1→i≤R→cell p g i j=g i j):
    ∀q l,q+l≤D+1→q≤R→spectrum p q l=g q l := by
  apply prefix_replay
  intro q l bounds inside
  rcases lt_or_eq_of_le bounds with low|edge
  · have d:q+l≤D:=by omega
    rw [MellinOddKKHigherRowCertificate.hereditary (b:=prev) (fun i j h=>common i j (h.trans d)),
      old q l d,common q l d]
  · exact diagonal q l edge inside

#print axioms step
end AdS4CFT3.MellinOddKKCertifiedRowPrefix
