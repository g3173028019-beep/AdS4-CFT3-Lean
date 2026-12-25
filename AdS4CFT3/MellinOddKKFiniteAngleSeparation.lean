import AdS4CFT3.MellinOddKKFiniteAngleCoordinates
/-!
# A separating physical angle polynomial below shell 354

A positive measure on 1/2≤u≤1 must give nonnegative expectation
to (1−u)(24u−13)²(29u−23)². The six finite primary estimates
instead give a strictly negative value through m=353. This is
stronger than failure of one chosen quadrature or of smoothness:
no distribution on the entire allowed angle interval can produce them.
-/
namespace AdS4CFT3.MellinOddKKFiniteAngleSeparation
open Finset
open MellinOddKKFiniteAngleCoordinates (num coefficients curve clear coordinate clear_pos)
open MellinOddKKTwoShellReadout (evaluate)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def w:Fin 6→ℚ:=![89401,-644943,1834791,-2572417,1777584,-484416]
def witness (m:ℚ):ℚ:=∑j:Fin 6,w j*curve m j
def polynomial (u:ℝ):ℝ:=(1-u)*(24*u-13)^2*(29*u-23)^2

theorem expansion (u:ℝ):polynomial u=∑j:Fin 6,(w j:ℝ)*u^j.val :=by
  norm_num [polynomial,w,Fin.sum_univ_succ];ring

theorem nonnegative {u:ℝ} (h:u≤1):0≤polynomial u:=by unfold polynomial;positivity [sub_nonneg.mpr h]

def N (m:ℚ):ℚ:=∑j:Fin 6,w j*num m j

theorem cast_witness {m:ℚ} (hm:5≤m):witness m=N m/clear m :=by
  unfold witness N;rw [sum_div];apply sum_congr rfl;intro i _;rw [coordinate hm,mul_div_assoc]

/-- The fractional chart (5+353v)/(1+v) covers the entire bounded
interval, not just the finitely many integer data. Clearing its
positive denominator leaves a polynomial with strictly negative
coefficients; the missing endpoint is included separately. -/
theorem chart {v:ℚ} (hv:0≤v):N ((5+353*v)/(1+v))<0 :=by
  norm_num [N,w,num,coefficients,evaluate,Fin.sum_univ_succ]
  field_simp (disch:=positivity)
  apply sub_pos.mp
  ring_nf
  positivity

theorem negative {m:ℚ} (lo:5≤m) (hi:m≤353):witness m<0 :=by
  rw [cast_witness lo];apply div_neg_of_neg_of_pos _ (clear_pos lo)
  rcases hi.eq_or_lt with rfl|smaller
  · decide +kernel
  · let v:ℚ:=(m-5)/(353-m)
    have d:0<353-m:=sub_pos.mpr smaller
    have h:0≤v:=div_nonneg (sub_nonneg.mpr lo) d.le
    have e:m=(5+353*v)/(1+v):=by
      apply (eq_div_iff (show 1+v≠0 by positivity)).2
      unfold v;field_simp [d.ne'];ring
    rw [e];exact chart h

#print axioms negative
end AdS4CFT3.MellinOddKKFiniteAngleSeparation
