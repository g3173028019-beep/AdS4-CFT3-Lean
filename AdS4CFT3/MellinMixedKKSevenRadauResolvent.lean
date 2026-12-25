import AdS4CFT3.MellinMixedKKRadauSevenSupport
/-!
# Two seven-moment Hermite transfer functions for the mixed KK cut

Each divided-difference remainder factors into the distance from a
physical angular endpoint times a squared radial orthogonal cubic.
Its sign sandwiches the entire *charge-dependent* cut instead of
merely locating one unseen coefficient. The two rational functions
use only moments through power six (the seventh moment is not input).
-/
namespace AdS4CFT3.MellinMixedKKSevenRadauResolvent
open Finset Set
open MellinMixedKKRadauSevenSupport (End edge cubic)
open MellinMixedKKRadauSevenWeights (d)
open MellinMixedKKSevenMomentCone (low high coeffLow coeffHigh)
noncomputable section
def w (s:End) (k:Fin 8):ℝ:=match s with | .lower=>coeffLow k | .upper=>-coeffHigh k
def poly (s:End) (y:ℝ):ℝ:=∑k:Fin 8,w s k*y^(k:ℕ)
def reverse (s:End) (z:ℝ):ℝ:=∑k:Fin 8,w s k*z^(7-(k:ℕ))
def cut (s:End) (z y:ℝ):ℝ:=∑k:Fin 8,w s k*z^(7-(k:ℕ))*∑j∈range k,z^j*y^j
def response (s:End) (z:ℝ):ℝ:=∑k:Fin 8,w s k*z^(7-(k:ℕ))*∑j∈range k,z^j*d j

theorem factor (s:End) (y:ℝ):poly s y=(y-edge s)*(cubic s y)^2 := by
  cases s <;> norm_num [poly,w,coeffLow,coeffHigh,Fin.sum_univ_succ,edge,cubic] <;> ring

theorem exact_remainder (s:End) (z y:ℝ):cut s z y*(1-z*y)=reverse s z-z^7*poly s y := by
  unfold cut reverse poly
  rw [sum_mul,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro k _
  have P:z^(7-(k:ℕ))*z^(k:ℕ)=z^7:=by rw [←pow_add,Nat.sub_add_cancel (show (k:ℕ)≤7 by omega)]
  have G:(∑j∈range k,z^j*y^j)*(1-z*y)=1-(z*y)^(k:ℕ):=by
    simp only [←mul_pow];linear_combination -geom_sum_mul (z*y) (k:ℕ)
  rw [mul_assoc,G,mul_pow]
  linear_combination -w s k*y^(k:ℕ)*P

def a (x:ℝ):ℝ:=184*x^3+195*x^2+48*x+2
def b (x:ℝ):ℝ:=133*x^3+204*x^2+84*x+8
def u (x:ℝ):ℝ:=10116*x^3+14396*x^2+5155*x+363
def v (x:ℝ):ℝ:=7312*x^3+6561*x^2+1132*x+10
def lower (x:ℝ):ℝ:=u x/(35*(x+1)*a x)
def upper (x:ℝ):ℝ:=v x/(35*x*b x)
def width (x:ℝ):ℝ:=4*(1-x)^7/(7*x*(x+1)*a x*b x)
theorem a_pos {x:ℝ} (h:0≤x):0<a x:=by unfold a;positivity
theorem b_pos {x:ℝ} (h:0≤x):0<b x:=by unfold b;positivity

theorem reverse_lo (x:ℝ):reverse .lower (1-x)=(x+1)*(a x)^2/2 :=by
  norm_num [reverse,w,coeffLow,Fin.sum_univ_succ,a];ring
theorem reverse_hi (x:ℝ):reverse .upper (1-x)=x*(b x)^2 :=by
  norm_num [reverse,w,coeffHigh,Fin.sum_univ_succ,b];ring

theorem response_lo (x:ℝ):response .lower (1-x)=a x*u x/70 :=by
  norm_num [response,w,coeffLow,Fin.sum_univ_succ,sum_range_succ,a,u,d];ring
theorem response_hi (x:ℝ):response .upper (1-x)=b x*v x/35 :=by
  norm_num [response,w,coeffHigh,Fin.sum_univ_succ,sum_range_succ,b,v,d];ring

theorem lower_recovered {x:ℝ} (h:0≤x):response .lower (1-x)/reverse .lower (1-x)=lower x :=by
  rw [reverse_lo,response_lo];unfold lower
  field_simp [(a_pos h).ne',show x+1≠0 by positivity] <;> ring
theorem upper_recovered {x:ℝ} (h:0<x):response .upper (1-x)/reverse .upper (1-x)=upper x :=by
  rw [reverse_hi,response_hi];unfold upper
  field_simp [(b_pos h.le).ne',h.ne'] <;> ring

theorem exact_width {x:ℝ} (h:0<x):upper x-lower x=width x :=by
  unfold upper lower width
  field_simp [(a_pos h.le).ne',(b_pos h.le).ne',h.ne',show x+1≠0 by positivity]
  unfold a b u v;ring

theorem edge_width : width 1=0 :=by norm_num [width]
theorem width_positive {x:ℝ} (h:0<x) (j:x<1):0<width x :=by
  unfold width;positivity [sub_pos.mpr j,a_pos h.le,b_pos h.le]
#print axioms exact_width
end
end AdS4CFT3.MellinMixedKKSevenRadauResolvent
