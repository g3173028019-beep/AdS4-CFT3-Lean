import AdS4CFT3.MellinOddKKFiniteAngleCoordinates
/-!
# Positive finite-angle reconstruction from shell 354 onward

The six fixed rational angles were chosen to span the full allowed
range of the empirical moments, including the first feasible charge
shell. The inverse Vandermonde matrix fixes the weights, so neither
the continuum law nor any unmeasured moments are inserted. Strict
positivity on the infinite half-line is certified by the signs of
the exact shifted numerator polynomials.
-/
namespace AdS4CFT3.MellinOddKKFiniteAngleAtoms
open Finset
open MellinOddKKFiniteAngleCoordinates (num coefficients curve clear coordinate clear_pos)
open MellinOddKKTwoShellReadout (evaluate)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def node:Fin 6→ℚ:=![1/2,33/61,2/3,50/63,9/10,1]
def inverse:Fin 6→Fin 6→ℚ:=![![23760/37,-798288/185,2118436/185,-2776912/185,1799124/185,-92232/37],![-12668944515/11412163,1305745881346/171182445,-4705245992871/228243260,816724623067/29770860,-1027029102016/57060815,7601366709/1630309],![601425/644,-8684091/1288,3073545/161,-1484001/56,5812641/322,-222345/46],![-98251217757/125169668,1465828774011/250339336,-537238981944/31292417,6185856972519/250339336,-1092011009481/62584834,302693145615/62584834],![13750000/34237,-313850000/102711,313737500/34237,-1389550000/102711,336387500/34237,-13725000/4891],![-7425/91,57318/91,-699481/364,1053965/364,-196068/91,8235/13]]
def weight (m:ℚ) (i:Fin 6):ℚ:=∑j:Fin 6,inverse i j*curve m j
def N (m:ℚ) (i:Fin 6):ℚ:=∑j:Fin 6,inverse i j*num m j

theorem support (i:Fin 6):1/2≤node i ∧ node i≤1 :=by fin_cases i <;> decide +kernel

theorem dual (i j:Fin 6):∑k:Fin 6,inverse k i*node k^j.val=if i=j then 1 else 0 :=by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem restore (m:ℚ) (j:Fin 6):∑k:Fin 6,weight m k*node k^j.val=curve m j :=by
  unfold weight
  simp only [sum_mul];rw [sum_comm]
  simp only [show ∀a b c:ℚ,a*b*c=b*(a*c) by intros;ring,←mul_sum,dual]
  simp

theorem unit (m:ℚ):∑i:Fin 6,weight m i=1:=by
  have H:=restore m 0
  norm_num [curve,MellinOddKKTwoShellReadout.extrap,MellinOddKKTwoShellReadout.read] at H
  exact H

theorem quotient {m:ℚ} (hm:5≤m) (i:Fin 6):weight m i=N m i/clear m :=by
  unfold weight N;rw [sum_div];apply sum_congr rfl;intro j _;rw [coordinate hm,mul_div_assoc]

theorem shifted {v:ℚ} (hv:0≤v) (i:Fin 6):0<N (354+v) i :=by
  fin_cases i <;> norm_num [N,inverse,num,coefficients,evaluate,Fin.sum_univ_succ]
    <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem positive {m:ℚ} (hm:354≤m) (i:Fin 6):0<weight m i :=by
  rw [quotient (by linarith)];apply div_pos _ (clear_pos (by linarith))
  convert! shifted (sub_nonneg.mpr hm) i using 2 <;> ring

#print axioms restore
#print axioms positive
end AdS4CFT3.MellinOddKKFiniteAngleAtoms
