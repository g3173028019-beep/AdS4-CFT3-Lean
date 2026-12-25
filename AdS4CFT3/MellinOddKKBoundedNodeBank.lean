import AdS4CFT3.MellinOddKKCachedLegContraction
/-!
# Isolating one radial/KK Mack node from its many Newton projections

The integral moment, external Ward head and all signs are unchanged.
Only the closed finite vector of integer-geometry Mack nodes is named.
A short certificate for an individual node may then contribute to more
than one source charge or angular moment at the same total twist.
-/
namespace AdS4CFT3.MellinOddKKBoundedNodeBank
open MellinOddKKIntegerReplay (block node)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKChargeReadout (head₀ mag₀ moment₀)
noncomputable section

def sampled (p i J d n:ℕ) (f:ℕ→ℚ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let values:=((List.range (J+1)).map f).toArray
  let difference (k:ℕ):ℚ:=addTerms (fun m=>(-1:ℚ)^m*(k.choose m:ℚ)*values[m]?.getD 0) (k+1)/k.factorial
  head₀ p i J*mag₀ A J d*addTerms (fun k=>difference k*moment₀ (A+d) n k) (J+1)

theorem original {V:ℤ} {p i J d:ℕ} (n:ℕ) (f:ℕ→ℚ)
    (hV:(p:ℤ)+4+2*i=V) (H:∀m,m≤J→node V J d m=f m):
    block p i J d n=sampled p i J d n f:=by
  have L:(List.range (J+1)).map (node V J d)=(List.range (J+1)).map f:=by
    apply List.map_congr_left
    intro m hm;exact H m (by have :=List.mem_range.mp hm;omega)
  unfold block sampled;rw [hV];dsimp only;rw [L]

#print axioms original
end
end AdS4CFT3.MellinOddKKBoundedNodeBank
