import AdS4CFT3.MellinOddKKLadderCache
import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-!
# Recovering a sixth-shell equation from the cached integer contraction

At each physical or interpolation charge keep one frame for all r and
one array of contracted values for all Newton differences in a block.
The resulting forward evaluation has the same Ward head, Barnes source,
and radial and spin subtraction as the original solver. A prospective
primary is never used to evaluate its own source residual.
-/
namespace AdS4CFT3.MellinOddKKPackedSixthReplay
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKChargeReadout (head₀ mag₀ moment₀ source₀)
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
def block (p i J d n : ℕ) : ℚ :=
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let nodes:=((List.range (J+1)).map (MellinOddKKLadderCache.node V J d)).toArray
  let diff (k:ℕ):ℚ:=addTerms (fun m=>(-1:ℚ)^m*(k.choose m:ℚ)*nodes[m]?.getD 0) (k+1)/k.factorial
  head₀ p i J*mag₀ A J d*addTerms (fun k=>diff k*moment₀ (A+d) n k) (J+1)
theorem block_eq (p i J d n:ℕ) : block p i J d n=MellinOddKKIntegerReplay.block p i J d n := by
  have N (V:ℤ) : MellinOddKKLadderCache.node V J d = MellinOddKKIntegerReplay.node V J d :=
    funext (fun m=>MellinOddKKLadderCache.node_eq V J d m)
  simp only [block,MellinOddKKIntegerReplay.block,N]

def read (g : ℕ→ℕ→ℚ) (p q l:ℕ) : ℚ :=
  (source₀ p q (2*l)-
    addTerms (fun i=>addTerms (fun j=>g i j*block p i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q-
    addTerms (fun j=>g q j*block p q (2*j) 0 (2*l)) l)/head₀ p q (2*l)
theorem read_eq (g : ℕ→ℕ→ℚ) (p q l:ℕ) :
    read g p q l = MellinOddKKHigherRowCertificate.trial g p q l := by
  simp only [read,MellinOddKKHigherRowCertificate.trial,block_eq]

def Test (q l k:ℕ) : Prop :=
  read (table ((k:ℚ)+2)) (k+2) q l = table ((k:ℚ)+2) q l
instance (q l k:ℕ) : Decidable (Test q l k) := inferInstanceAs (Decidable (_=_))
theorem point {q l k:ℕ} (h:Test q l k) : meshPoint table q l k := by
  simpa only [Test,meshPoint,read_eq] using h

theorem one {q l k:ℕ} (h:Test q l k) : interval table q l k 1 := by
  intro i
  have E:i.val=0:=by omega
  simpa only [E,Nat.add_zero] using point h

#print axioms point
end AdS4CFT3.MellinOddKKPackedSixthReplay
