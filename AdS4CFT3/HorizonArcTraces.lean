import AdS4CFT3.HorizonClippedCoords
import AdS4CFT3.HorizonShearUV
/-! # Exact UV source and response equations for the two distinct arcs -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Arcs
open Graph OddK
def uv(s k:ℝ):=field s k 0
def pv(s k:ℝ):=mom s k 0
lemma uv_lip:BoundedLip (ext uv):=ext_lip (U:=2*Real.exp 8) (V:=16*Real.exp 8) (by positivity) (by positivity)
 (fun hs hk=>(field_bound hs hk (by norm_num : (0:ℝ)∈Icc 0 1)).trans (Zbound hs hk)) (fun hs ht hk hj=>f_diff hs ht hk hj (by norm_num))
lemma pv_lip:BoundedLip (ext pv):=ext_lip (U:=14*Real.exp 8) (V:=130*Real.exp 8) (by positivity) (by positivity) (fun hs hk=>mom0_norm hs hk) (fun a b c d=>mom0_diff a b c d)
lemma avg_lip:BoundedLip (ext avg):=ext_lip (U:=2*Real.exp 8) (V:=16*Real.exp 8) (by positivity) (by positivity) (fun hs hk=>avg_norm hs hk) (fun a b c d=>avg_diff a b c d)
lemma L_lip:BoundedLip (ext L):=bound_add (bound_mul k_lip uv_lip) (bound_mul (bound_const 6) avg_lip)
lemma M_lip:BoundedLip (ext M):=by
  have z:=bound_add (bound_mul k_lip pv_lip) (bound_neg (bound_mul (bound_const 3) uv_lip))
  change BoundedLip (fun k x=>kc k x*mom (sc k x) (kc k x) 0-3*field (sc k x) (kc k x) 0)
  simpa only [sub_eq_add_neg,ext,M,uv,pv] using z
def rz(k x:ℝ):=(1/2)*ext L k x*(1/sc k x)
def rp(k x:ℝ):=rz k x+ -((1/2)*ext M k x*(1/sc k x)*(1/sc k x))
lemma inv_lip:BoundedLip (fun k x=>1/sc k x):=bound_inv s_lip (fun k x=>(s_mem k x).1)
lemma rz_lip:BoundedLip rz:=bound_mul (bound_mul (bound_const (1/2)) L_lip) inv_lip
lemma rp_lip:BoundedLip rp:=bound_add rz_lip (bound_neg (bound_mul (bound_mul (bound_mul (bound_const (1/2)) M_lip) inv_lip) inv_lip))
lemma rz_core:rz (-3) 0=L Paths.star (-3)/3:=by rw[rz,ext_id core_box,sc_id core_box,freq_core];unfold Paths.star;ring
lemma rp_core:rp (-3) 0=rz (-3) 0-(2/9)*M Paths.star (-3):=by rw[rp,ext_id core_box,sc_id core_box,freq_core];unfold Paths.star;ring
theorem tangents:0<rz (-3) 0 ∧ rz (-3) 0<rp (-3) 0:=by
  constructor
  · rw[rz_core];exact div_pos center_L (by norm_num)
  · rw[rp_core,center_M];nlinarith [show 0<core 0 from Real.exp_pos _]
lemma x_freq(k x:ℝ):Darboux.x (freq k x) k=x:=by unfold Darboux.x freq;ring
def source(k x:ℝ):=B (freq k x) k-freq k x*A (freq k x) k
def normal(k x:ℝ):=k^2*A (freq k x) k
lemma zero_factor{k x:ℝ}(h:InBox k x):A (freq k x) k=2*freq k x*(-3+x*rz k x-k):=by
  rw[A_trace h.2.2.1 h.1,x_freq,rz,ext_id h,sc_id h];unfold Darboux.delta
  field_simp [show freq k x≠0 by linarith [h.2.2.1]] <;> ring
lemma pole_factor{k x:ℝ}(h:InBox k x):source k x=2*(freq k x)^2*(k-(-3+x*rp k x)):=by
  rw[source,B_trace,A_trace h.2.2.1 h.1,x_freq,rp,rz,ext_id h,ext_id h,sc_id h];unfold Darboux.delta
  field_simp [show freq k x≠0 by linarith [h.2.2.1]] <;> ring
lemma zero_iff{k x:ℝ}(h:InBox k x):A (freq k x) k=0 ↔ k= -3+x*rz k x:=by
  rw[zero_factor h,mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) (show freq k x≠0 by linarith [h.2.2.1])),sub_eq_zero,eq_comm]
lemma pole_iff{k x:ℝ}(h:InBox k x):source k x=0 ↔ k= -3+x*rp k x:=by
  rw[pole_factor h,mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 (show freq k x≠0 by linarith [h.2.2.1]))),sub_eq_zero]
end AdS4CFT3.Planar.Hor.Arcs
