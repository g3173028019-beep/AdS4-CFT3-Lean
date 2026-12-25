import AdS4CFT3.MellinOddKKThirdLowRadialWeight
/-!
# The radial sum of the third-lowest physical wave in closed products

The original radial support is r≤e where total depth is e+2.
The common degree-two weight is reduced to the three genuinely
balanced/contiguous scalar ladder sums. The shifted companion
of order two has its own proved terminating readout.
-/
namespace AdS4CFT3.MellinOddKKThirdLowRadialClosed
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKThirdLowRadialWeight (weight term_exact)
open MellinOddKKLowestWaveBalancedRadialSum (term parameter)
noncomputable section

def closed (A:ℚ) (J e:ℕ):ℚ:=
    let b:=parameter J (e+2)
    let t:=A+J+1/2
    ((e+2:ℕ):ℚ)*((e+1:ℕ):ℚ)*b*(b+1)/16*
      (poch A e*poch (A+J-e) e-
        MellinOddKKNearLowestWeightedRadialSum.shifted A J e/t+
        3*(poch (1/2) e*poch (parameter J e) e*MellinOddKKDoubleShiftedRadialSum.doubleRatio A J e)/(4*t*(t+1)))

theorem exact {A:ℚ} (hA:1/2<A) (J e:ℕ) (H:2*(e+2)≤J):
    (∑r∈range (e+1),term A J (e+2) r*weight A J (e+2) r)=closed A J e:=by
  rw [sum_congr rfl (fun r hr=>term_exact hA J e r H (by have:=mem_range.mp hr;omega)),←mul_sum,sum_add_distrib,sum_sub_distrib]
  simp only [div_eq_mul_inv,←sum_mul,←mul_sum]
  rw [MellinOddKKLowestWaveBalancedRadialSum.exact hA J e (by omega),
    MellinOddKKShiftedRadialSum.exact hA J e (by omega),
    MellinOddKKDoubleShiftedRadialSum.exact hA J e (by omega)]
  unfold closed MellinOddKKNearLowestWeightedRadialSum.shifted
  dsimp only
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdLowRadialClosed
