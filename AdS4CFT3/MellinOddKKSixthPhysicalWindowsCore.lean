import AdS4CFT3.MellinOddKKChargeReadout
/-!
# Unique original finite real Ward window, dependency-minimal interface

The original Window definition is moved verbatim under its original
namespace. This avoids numerical sixth-cut dependencies when using the
all-depth real Ward theorem in a further measured spinning wedge.
The old module re-exports this definition and keeps every former proof.
-/
namespace AdS4CFT3.MellinOddKKSixthPhysicalWindows
open Finset
open MellinOddKKChargeReadout (spectrum source₀ block₀ head₀)
noncomputable section

def Window (D:ℕ) (p:ℚ) (A:ℝ) (Y:ℕ→ℕ→ℝ):Prop:=∀q l,q+l≤D→
  A*(source₀ p q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),Y i j*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,Y q j*(block₀ p q (2*j) 0 (2*l):ℝ))+
    Y q l*(head₀ p q (2*l):ℝ)

end
end AdS4CFT3.MellinOddKKSixthPhysicalWindows
