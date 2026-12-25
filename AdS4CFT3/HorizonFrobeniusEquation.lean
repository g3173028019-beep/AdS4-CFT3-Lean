import AdS4CFT3.HorizonFrobeniusMoments
/-! # The convergent complex expansion solves the actual odd master
The coefficient recurrence is summed, not inferred from a formal formal
power series. The center is the regular future horizon, t=1−u. -/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Frob
def pol(b c d:ℂ)(n:ℕ):ℂ:=b*(n:ℂ)^2+c*(n:ℂ)+d
lemma poly_sum{s K t:ℂ}(w:Window s K)(ht:‖t‖≤9/8)(b c d:ℂ):
 HasSum (fun n=>pol b c d n*a s K n*t^n) (b*mom 2 s K t+c*mom 1 s K t+d*mom 0 s K t):=by
  apply ((((sums 2 w ht).mul_left b).add ((sums 1 w ht).mul_left c)).add ((sums 0 w ht).mul_left d)).congr_fun
  intro n;unfold pol term;ring
lemma euler_eq{s K t:ℂ}(w:Window s K)(ht:‖t‖≤9/8):
 (3-3*t+t^2)*mom 2 s K t+(2*s-3*t+2*t^2)*mom 1 s K t-t*(K-3+3*t)*mom 0 s K t=0:=by
  let P:=fun n:ℕ=>pol 3 (2*s) 0 n*a s K n*t^n
  let out:=3*mom 2 s K t+2*s*mom 1 s K t
  have hP:HasSum P out:=by simpa only [P,out,zero_mul,add_zero] using poly_sum w ht 3 (2*s) 0
  have hS:HasSum (fun n=>P (n+1)) out:=by
    apply (hasSum_nat_add_iff (f:=P) 1).2;simpa [P,pol] using hP
  let Q:=fun n:ℕ=>(3*(n:ℂ)*((n:ℂ)+1)+K-3)*a s K n*t^(n+1)
  have mid:HasSum Q (t*(3*mom 2 s K t+3*mom 1 s K t+(K-3)*mom 0 s K t)):=by
    apply ((poly_sum w ht 3 3 (K-3)).mul_left t).congr_fun;intro n;unfold Q pol;rw[pow_succ];ring
  let V:=fun n:ℕ=>((n:ℂ)^2-4)*prev s K n*t^(n+1)
  let Y:=t^2*(mom 2 s K t+2*mom 1 s K t-3*mom 0 s K t)
  have hV:HasSum V Y:=by
    have su:HasSum (fun n=>V (n+1)) Y:=by
      have p:=((poly_sum w ht 1 2 (-3)).mul_left (t^2))
      have py:t^2*(1*mom 2 s K t+2*mom 1 s K t+(-3)*mom 0 s K t)=Y:=by unfold Y;ring
      rw[py] at p;apply p.congr_fun;intro n;unfold V pol;rw[prevS,Nat.cast_add_one,pow_succ t (n+1),pow_succ t n];ring
    have z:=su.zero_add;simpa [V] using z
  have zero:HasSum (fun _:ℕ=>(0:ℂ)) (out-t*(3*mom 2 s K t+3*mom 1 s K t+(K-3)*mom 0 s K t)+Y):=by
    apply ((hS.sub mid).add hV).congr_fun;intro n
    change 0=P (n+1)-Q n+V n;unfold P Q V pol
    have e:=recurrence w n;unfold D at e;push_cast at e ⊢
    linear_combination (norm:=ring) -(t^(n+1))*e
  have e:=zero.unique hasSum_zero;unfold out Y at e
  linear_combination (norm:=ring) e
def z(s K t:ℂ):=mom 0 s K t
def zp(s K:ℂ):=deriv (z s K)
def zpp(s K:ℂ):=deriv (zp s K)
lemma zp_holo{s K:ℂ}(w:Window s K):DifferentiableOn ℂ (zp s K) (ball (0:ℂ) (9/8)):=(radial_holo 0 w).deriv isOpen_ball
lemma second{s K t:ℂ}(w:Window s K)(ht:‖t‖<9/8):
 t*(zp s K t+t*zpp s K t)=mom 2 s K t:=by
  have t0:=inner_mem ht
  have a:HasDerivAt (zp s K) (zpp s K t) t:=((zp_holo w).differentiableAt (isOpen_ball.mem_nhds t0)).hasDerivAt
  have b:HasDerivAt (fun u=>u*zp s K u) (zp s K t+t*zpp s K t) t:=by simpa using (hasDerivAt_id' t).fun_mul a
  have c:HasDerivAt (mom 1 s K) (zp s K t+t*zpp s K t) t:=by
    apply b.congr_of_eventuallyEq;filter_upwards [isOpen_ball.mem_nhds t0] with u hu
    exact (euler 0 w (mem_ball_zero_iff.mp hu)).symm
  have d:=euler 1 w ht;rw[c.deriv] at d;exact d
theorem ode_nonzero{s K t:ℂ}(w:Window s K)(ht:‖t‖<9/8)(nz:t≠0):
 (3*t-3*t^2+t^3)*zpp s K t+(3+2*s-6*t+3*t^2)*zp s K t-(K-3+3*t)*z s K t=0:=by
  suffices E:t*((3*t-3*t^2+t^3)*zpp s K t+(3+2*s-6*t+3*t^2)*zp s K t-(K-3+3*t)*z s K t)=0 from (mul_eq_zero.mp E).resolve_left nz
  have h:=euler_eq w ht.le
  rw[←second w ht,←euler 0 w ht] at h
  change _+_* (t*zp s K t)-_*z s K t=0 at h
  linear_combination (norm:=ring) h
lemma zpC{s K:ℂ}(w:Window s K):ContinuousOn (zp s K) (ball (0:ℂ) (9/8)):=(zp_holo w).continuousOn
lemma zppC{s K:ℂ}(w:Window s K):ContinuousOn (zpp s K) (ball (0:ℂ) (9/8)):=((zp_holo w).deriv isOpen_ball).continuousOn
@[simp] theorem normalized(s K:ℂ):z s K 0=1:=by
  unfold z mom;rw[tsum_eq_single 0]
  · simp [term]
  · intro n hn;simp [term,zero_pow hn]
end AdS4CFT3.Planar.Hor.Frob
