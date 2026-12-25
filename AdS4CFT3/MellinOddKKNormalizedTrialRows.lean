import AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrenceCore
/-!
# Certify new physical rows entirely in dimensionless normalization

A finite normalized candidate table is only an arithmetic
witness. Each actual original source equation and each retained
descendant must still be satisfied. The exact dimensionless
radial recurrence proves row locality and increasing-diagonal
advancement, without evaluating the long-spin absolute
normalization until the final conversion. This gives a smaller
certificate format for further actual optical-cut grids.
-/
namespace AdS4CFT3.MellinOddKKNormalizedTrialRows
open Finset
open MellinOddKKChargeReadout (a₀ head₀ spectrum)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (reduced)
open MellinOddKKRelativeSpinSource (radial spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKNormalizedPhysicalRecurrence (normalized)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
noncomputable section

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun u=>spin (a₀ p) (2*l) (k+u)*g i (l+k+u)*
    relative p i (l+k+u) (q-i) l) n

def band (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun i=>strip g p q l (start+i) 0 (q-(start+i)+1)) n

def source (p q l:ℕ):ℚ:=
  radial (a₀ p) (2*l) q*
    addTerms (fun k=>MellinOddKKChargeReadout.residue₀ p q k*
      MellinOddKKSpinFactoredSource.ratio (MellinOddKKChargeReadout.B₀ p+q) (q-k) (2*l)) (q+1)

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=source p q l-band g p q l 0 q

theorem source_exact (p q l:ℕ):source p q l=radial (a₀ p) (2*l) q*reduced p q l:=by
  unfold source reduced
  rw [addTerms_range]

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)):
    trial (normalized p) p q l=normalized p q l:=by
  rw [MellinOddKKNormalizedPhysicalRecurrence.actual p q l hp]
  unfold trial band strip
  rw [source_exact]
  simp only [addTerms_range,Nat.zero_add,Nat.add_zero]

theorem locality (p q l:ℕ) (u v:ℕ→ℕ→ℚ)
    (H:∀i k,i<q→k≤q-i→u i (l+k)=v i (l+k)):
    trial u p q l=trial v p q l:=by
  unfold trial band strip
  congr 1
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro i hi
  simp only [Nat.zero_add]
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro k hk
  simp only [Nat.add_zero,Nat.zero_add]
  rw [H i k hi (by omega)]

theorem advance {p D:ℕ} {g:ℕ→ℕ→ℚ} (hp:1<(p:ℚ))
    (earlier:∀q l,q+l<D→normalized p q l=g q l)
    (edge:∀q:Fin (D+1),trial g p q.val (D-q.val)=g q.val (D-q.val)):
    ∀q l,q+l≤D→normalized p q l=g q l:=by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    intro l Q
    by_cases B:q+l<D
    · exact earlier q l B
    · rw [←actual p q l hp,locality p q l (normalized p) g]
      · have E:=edge ⟨q,by omega⟩
        change trial g p q (D-q)=g q (D-q) at E
        rwa [show D-q=l by omega] at E
      · intro i k I K;exact ih i I (l+k) (by omega)

theorem to_absolute (p q l:ℕ) (hp:1<(p:ℚ)) {v:ℚ} (H:normalized p q l=v):
    spectrum p q l=weight (a₀ p) (2*l)*v/head₀ p q (2*l):=by
  rw [←H];unfold normalized
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  have P:head₀ p q (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne'
  field_simp [W,P]

theorem strip_append (g:ℕ→ℕ→ℚ) (p q l i k a b:ℕ):
    strip g p q l i k (a+b)=strip g p q l i k a+strip g p q l i (k+a) b:=by
  simpa only [strip,Nat.add_assoc] using MellinOddKKIndividualTraceStrips.partition
    (fun u=>spin (a₀ p) (2*l) (k+u)*g i (l+k+u)*relative p i (l+k+u) (q-i) l) a b

theorem band_append (g:ℕ→ℕ→ℚ) (p q l start a b:ℕ):
    band g p q l start (a+b)=band g p q l start a+band g p q l (start+a) b:=by
  simpa only [band,Nat.add_assoc] using MellinOddKKIndividualTraceStrips.partition
    (fun i=>strip g p q l (start+i) 0 (q-(start+i)+1)) a b

#print axioms advance
#print axioms to_absolute
end
end AdS4CFT3.MellinOddKKNormalizedTrialRows
