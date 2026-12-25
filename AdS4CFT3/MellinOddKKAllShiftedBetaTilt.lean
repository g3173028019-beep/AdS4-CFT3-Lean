import AdS4CFT3.MellinOddKKAllCenteredBetaInsertions
import AdS4CFT3.MellinOddKKShiftedBetaLowTilt
/-!
# All integral excess tilts of the original angular beta difference

Use the exact original centered-tilt expansion, the general
centered insertion identity, parity, and the actual zero/one
insertion closed products. Thus arbitrary displacement t needs
only short t-dependent sums and original rising factorials, not
the original angular difference sum of length n+1. The full
physical outer radial contraction is a separate step.
-/
namespace AdS4CFT3.MellinOddKKAllShiftedBetaTilt
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKWeightedCenteredDifference (centeredWeighted vanishes_if_odd)
open MellinOddKKAllCenteredBetaInsertions (shiftFactor all_insertions)
open MellinOddKKWeightedBetaEvenShift (rec)
noncomputable section

def base (u v:ℚ) (n:ℕ):ℚ:=
  let d:=n/2
  if n%2=0 then (1/4:ℚ)^d*poch (1/2) d*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+1/2) d
  else -(1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/(v+1/2)*
    MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d

theorem base_exact {u v:ℚ} (hu:0<u) (hv:0<v) (n:ℕ):
    centeredWeighted u v n (n%2)=base u v n:=by
  unfold base
  split_ifs with E
  · rw [E]
    conv_lhs=>rw [show n=2*(n/2) by omega]
    exact MellinOddKKWeightedBetaEvenShift.even_zero hu hv _
  · rw [show n%2=1 by omega]
    conv_lhs=>rw [show n=2*(n/2)+1 by omega]
    exact MellinOddKKWeightedBetaOddShift.odd_one hu hv _

def insertion (u v:ℚ) (n b:ℕ):ℚ:=
  if (n+b)%2=0 then
    ∑j∈range (b/2+1),((b/2).choose j:ℚ)*shiftFactor v j*base u (v+j) n
  else 0

theorem insertion_exact {u v:ℚ} (hu:0<u) (hv:0<v) (n b:ℕ):
    centeredWeighted u v n b=insertion u v n b:=by
  unfold insertion
  split_ifs with E
  · have B:b=n%2+2*(b/2):=by omega
    conv_lhs=>rw [B]
    rw [all_insertions u hv]
    apply sum_congr rfl
    intro j _
    rw [base_exact hu (by positivity:0<v+j)]
  · exact vanishes_if_odd u v n b E

def short (u v:ℚ) (n t:ℕ):ℚ:=
    ((1/2:ℚ)^t/B v v t 0)*
      ∑b∈range (t+1),(-1:ℚ)^b*(t.choose b:ℚ)*insertion u v n b

theorem actual {u v:ℚ} (hu:0<u) (hv:0<v) (n t:ℕ):
    shifted u (v+t) v n=short u v n t:=by
  rw [MellinOddKKShiftedBetaCenteredFormula.actual hu hv n t]
  unfold MellinOddKKShiftedBetaCenteredFormula.reduced short
  rw [Finset.sum_congr rfl (fun b _=>by
    rw [insertion_exact hu hv])]
  ring

#print axioms insertion_exact
#print axioms actual
end
end AdS4CFT3.MellinOddKKAllShiftedBetaTilt
