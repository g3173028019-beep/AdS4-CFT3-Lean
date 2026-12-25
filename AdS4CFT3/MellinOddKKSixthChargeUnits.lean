import AdS4CFT3.MellinOddKKSixthSevenRawBins
/-!
# Restoring and removing different physical units in each of the seven bins

The mixed Einstein coefficient may carry a signed, charge-dependent
overall factor. A finite difference of *unadjusted* dimensionful
amplitudes would then be the wrong quantity. Start with the raw
four-point equations in their actual units, with no normalized OPE
answers supplied. Dividing each bin by its own nonzero tree
normalization recovers precisely the mixed CFT stencil.
-/
namespace AdS4CFT3.MellinOddKKSixthChargeUnits
open Finset
open MellinOddKKChargeReadout (source₀ block₀ head₀ spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeVertexProduct (vertex)
open MellinOddKKSixthFiniteSource (Expansion)
noncomputable section

def Raw (p:ℚ) (A:ℝ) (Y:ℕ→ℕ→ℝ):Prop:=∀q l,q+l≤6→
  A*(source₀ p q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),Y i j*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,Y q j*(block₀ p q (2*j) 0 (2*l):ℝ))+
    Y q l*(head₀ p q (2*l):ℝ)

theorem normalize {p:ℚ} {A:ℝ} (nz:A≠0) {Y:ℕ→ℕ→ℝ} (H:Raw p A Y):
    Expansion 6 p (fun i j=>Y i j/A) :=by
  intro q l d _
  have eq:=congrArg (fun x:ℝ=>x*A⁻¹) (H q l d)
  have swap (a v:ℝ):a*v*A⁻¹=(a/A)*v:=by ring
  simpa only [add_mul,Finset.sum_mul,swap,div_self nz,one_mul] using eq

theorem primary {p:ℚ} (reg:1<p) {A:ℝ} (nz:A≠0) {Y:ℕ→ℕ→ℝ} (H:Raw p A Y)
    {q l:ℕ} (d:q+l≤6):Y q l/A=(spectrum p q l:ℝ):=
  MellinOddKKSixthFiniteSource.recover reg (normalize nz H) q l d (by omega)

def observed (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ):ℝ:=
  ((b:ℝ)+8)^6*∑j ∈ range 7,(-1:ℝ)^(6-j)*((6:ℕ).choose j:ℝ)*
    (Y (b+(6-j)) j 0/A (b+(6-j))*(vertex j ((b+(6-j):ℕ):ℚ):ℝ))
theorem exact (A:ℕ→ℝ) (nz:∀b,A b≠0) (Y:ℕ→ℕ→ℕ→ℝ)
    (H:∀k,Raw (oddCharge k) (A k) (Y k)) (b:ℕ):
    observed A Y b=(MellinOddKKSixthSevenRawBins.measured b:ℝ):=by
  unfold observed MellinOddKKSixthSevenRawBins.measured MellinOddKKSeventhStaggeredReadout.stencil
  push_cast
  congr 1
  · congr 1;ring
  · apply sum_congr rfl;intro j hj
    have jj:j≤6:=by have:=mem_range.mp hj;omega
    have reg:1<oddCharge (b+(6-j)):=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) (b+(6-j))]
    rw [primary reg (nz _) (H _) (q:=j) (l:=0) (by omega)]
#print axioms exact
end
end AdS4CFT3.MellinOddKKSixthChargeUnits
