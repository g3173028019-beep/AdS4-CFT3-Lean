import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Independently checkable radial trace strips for deep source shells

The Barnes source, head and all four Mack legs are unchanged. Instead
of normalizing an entire descendant net in a single kernel reduction,
partition by ancestor radial level and split the longest spin runs.
Source values are still checked; the temporary rational strip values
are not oracle assumptions in the final equality.
-/
namespace AdS4CFT3.MellinOddKKIndividualTraceStrips
open MellinOddKKIntegerReplay (block)
open MellinOddKKChargeReadout (source₀ head₀)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKHigherRowCertificate (trial addTerms_congr)

theorem partition (v:ℕ→ℚ) (k n:ℕ):
    addTerms v (k+n)=addTerms v k+addTerms (fun a=>v (k+a)) n:=by
  induction n with
  | zero=>simp [addTerms]
  | succ n ih=>rw [Nat.add_succ,addTerms,ih,addTerms];ring

def product (g:ℕ→ℕ→ℚ) (p q l i j:ℕ):ℚ:=
  g i j*block p i (2*j) (q-i) (2*l)

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun a=>product g p q l i (k+a)) n

theorem partition_strip (g:ℕ→ℕ→ℚ) (p q l i k a b:ℕ):
    strip g p q l i k (a+b)=strip g p q l i k a+strip g p q l i (k+a) b:=by
  simpa only [strip,Nat.add_assoc] using
    partition (fun t=>product g p q l i (k+t)) a b

/-- The last strip is the same-shell angular subtraction; the single
new primary whose value is being extracted is never fed into it. -/
theorem assemble (g:ℕ→ℕ→ℚ) (p q l:ℕ) (r:ℕ→ℚ) (a:ℚ)
    (traces:∀i,i<q→strip g p q l i 0 (l+(q-i)+1)=r i)
    (angles:strip g p q l q 0 l=a) :
    trial g p q l=(source₀ p q (2*l)-addTerms r q-a)/head₀ p q (2*l):=by
  have same:=addTerms_congr _ _ q traces
  simp only [strip,product,Nat.zero_add,Nat.sub_self] at same angles
  unfold trial
  rw [same,angles]

#print axioms assemble
end AdS4CFT3.MellinOddKKIndividualTraceStrips
