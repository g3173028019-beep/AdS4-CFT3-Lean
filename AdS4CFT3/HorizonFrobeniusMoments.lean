import AdS4CFT3.HorizonFrobeniusDecay
/-! # Holomorphic radial sums across the whole interval, including the UV
Euler moments M_j = Σ n^j a_n t^n have a summable majorant even on
|t|≤9/8. Parameters may vary along *any* holomorphic complex curve. -/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Frob
def term(m:ℕ)(s K t:ℂ)(n:ℕ):ℂ:=(n:ℂ)^m*a s K n*t^n
def mom(m:ℕ)(s K t:ℂ):=∑'n,term m s K t n
def W(m n:ℕ):ℝ:=C*((n:ℝ)^m*(63/64)^n)
lemma Ws(m:ℕ):Summable (W m):=(summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) m (r:=63/64) (by norm_num)).mul_left C
lemma bound_term{m n:ℕ}{s K t:ℂ}(w:Window s K)(ht:‖t‖≤9/8):‖term m s K t n‖≤W m n:=by
  rw[term,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  calc _≤((n:ℝ)^m*(C*(7/8)^n))*(9/8)^n:=mul_le_mul (mul_le_mul_of_nonneg_left (uniform_decay w n) (by positivity)) (pow_le_pow_left₀ (norm_nonneg t) ht n) (by positivity) (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) m) (mul_nonneg Cpos.le (pow_nonneg (by norm_num) n)))
       _=W m n:=by unfold W;rw[show (63/64:ℝ)=(7/8)*(9/8) by norm_num,mul_pow];ring
lemma sums(m:ℕ){s K t:ℂ}(w:Window s K)(ht:‖t‖≤9/8):HasSum (term m s K t) (mom m s K t):=
 (Summable.of_norm_bounded (Ws m) fun n=>bound_term w ht).hasSum
lemma coeff_holo{U:Set ℂ}{s K:ℂ→ℂ}(hs:DifferentiableOn ℂ s U)(hk:DifferentiableOn ℂ K U)(w:∀z∈U,Window (s z) (K z))(n:ℕ):
 DifferentiableOn ℂ (fun z=>a (s z) (K z) n) U ∧ DifferentiableOn ℂ (fun z=>prev (s z) (K z) n) U:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have ht:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have d:DifferentiableOn ℂ (fun z=>D (s z) ((n:ℝ)+1)) U:=by unfold D;fun_prop
    have nz:∀z∈U,D (s z) ((n:ℝ)+1)≠0:=fun z hz=>D_ne (w z hz).1 ht
    have y:DifferentiableOn ℂ (fun z=>ca (s z) (K z) ((n:ℝ)+1)) U:=by unfold ca;apply DifferentiableOn.div _ d nz;fun_prop
    have b:DifferentiableOn ℂ (fun z=>cb (s z) ((n:ℝ)+1)) U:=by unfold cb;apply DifferentiableOn.div _ d nz;fun_prop
    refine ⟨?_,by simpa only [prevS] using ih.1⟩
    simp only [step];exact (y.mul ih.1).add (b.mul ih.2)
theorem holo(m:ℕ){U:Set ℂ}(op:IsOpen U){s K t:ℂ→ℂ}(hs:DifferentiableOn ℂ s U)(hk:DifferentiableOn ℂ K U)(ht:DifferentiableOn ℂ t U)
 (w:∀z∈U,Window (s z) (K z))(r:∀z∈U,‖t z‖≤9/8):
 DifferentiableOn ℂ (fun z=>mom m (s z) (K z) (t z)) U:=by
  refine Complex.differentiableOn_tsum_of_summable_norm (F:=fun n z=>term m (s z) (K z) (t z) n) (Ws m) ?_ op ?_
  · intro n;unfold term
    have a:= (coeff_holo hs hk w n).1
    exact (((differentiableOn_const ((n:ℂ)^m)).mul a).mul (ht.pow _))
  · intro n z h;exact bound_term (w z h) (r z h)
lemma inner_mem{t:ℂ}(h:‖t‖<9/8):t∈ball (0:ℂ) (9/8):=by simpa using h
lemma ball_norm {t:ℂ}(h:t∈ball (0:ℂ) (9/8)):‖t‖≤9/8:=by simpa using (mem_ball_zero_iff.mp h).le
lemma radial_holo(m:ℕ){s K:ℂ}(w:Window s K):DifferentiableOn ℂ (mom m s K) (ball (0:ℂ) (9/8)):=holo m isOpen_ball (differentiableOn_const s) (differentiableOn_const K) differentiableOn_id (fun _ _=>w) (fun _ h=>ball_norm h)
lemma euler_term(m n:ℕ)(s K t:ℂ):t*deriv (fun z=>term m s K z n) t=term (m+1) s K t n:=by
  have d:HasDerivAt (fun z=>term m s K z n) ((n:ℂ)^m*a s K n*((n:ℂ)*t^(n-1))) t:=((hasDerivAt_pow n t).const_mul _)
  rw[d.deriv];unfold term
  cases n with
  | zero=>simp
  | succ n=>rw[Nat.succ_sub_one,pow_succ t,pow_succ (↑(n+1):ℂ)];ring
theorem euler(m:ℕ){s K t:ℂ}(w:Window s K)(ht:‖t‖<9/8):
 t*deriv (mom m s K) t=mom (m+1) s K t:=by
  let U:=ball (0:ℂ) (9/8)
  have hd(n:ℕ):DifferentiableOn ℂ (fun z=>term m s K z n) U:=by unfold term;fun_prop
  have d:=Complex.hasSum_deriv_of_summable_norm (F:=fun n z=>term m s K z n) (Ws m) hd isOpen_ball (fun n z h=>bound_term w (ball_norm h)) (inner_mem ht)
  have H:HasSum (term (m+1) s K t) (t*deriv (mom m s K) t):=(d.mul_left t).congr_fun (fun n=>(euler_term m n s K t).symm)
  exact H.unique (sums (m+1) w ht.le)
end AdS4CFT3.Planar.Hor.Frob
