import AdS4CFT3.HorizonFrobeniusRecurrence
/-! # Convergence past the AdS boundary, uniformly for complex sources
The limiting indicial transfer roots (1±i/√3)/2 have modulus 1/√3;
bounding the recurrence by absolute scalar coefficients separately would
lose this cancellation and would not reach the UV endpoint t=1. -/
noncomputable section
open Real Complex Set Filter
namespace AdS4CFT3.Planar.Hor.Frob
def q:ℝ:=Real.sqrt (1/3)
lemma qp:0<q:=Real.sqrt_pos_of_pos (by norm_num)
lemma qs:q^2=1/3:=Real.sq_sqrt (by norm_num)
lemma qbox:1/2<q ∧ q<3/5:=by constructor <;> nlinarith [qs,qp]
def plus:ℂ:=⟨1/2,q/2⟩
def minus:ℂ:=⟨1/2,-q/2⟩
lemma roots_sum:plus+minus=1:=by apply Complex.ext <;> norm_num [plus,minus] <;> ring
lemma roots_product:plus*minus=1/3:=by apply Complex.ext <;> norm_num [plus,minus,Complex.mul_re,Complex.mul_im] <;> nlinarith [qs]
lemma norm_plus:‖plus‖=q:=by
  have h:‖plus‖^2=1/3:=by rw[←Complex.normSq_eq_norm_sq];change (1/2:ℝ)*(1/2)+(q/2)*(q/2)=_;nlinarith [qs]
  nlinarith [qs,qp,norm_nonneg plus]
lemma norm_minus:‖minus‖=q:=by
  have h:‖minus‖^2=1/3:=by rw[←Complex.normSq_eq_norm_sq];change (1/2:ℝ)*(1/2)+(-q/2)*(-q/2)=_;nlinarith [qs]
  nlinarith [qs,qp,norm_nonneg minus]
lemma gap:‖plus-minus‖=q:=by
  have h:‖plus-minus‖^2=q^2:=by rw[←Complex.normSq_eq_norm_sq];change ((1/2:ℝ)-1/2)*((1/2:ℝ)-1/2)+(q/2- -q/2)*(q/2- -q/2)=_;ring
  nlinarith [qp,norm_nonneg (plus-minus)]
def sz(y b:ℂ):=max ‖y-plus*b‖ ‖y-minus*b‖
lemma sz_pos(y b:ℂ):0≤sz y b:=(norm_nonneg _).trans (le_max_left ..)
lemma prev_le(y b:ℂ):‖b‖≤4*sz y b:=by
  have h:‖(plus-minus)*b‖≤2*sz y b:=by
    rw[show (plus-minus)*b=(y-minus*b)-(y-plus*b) by ring]
    exact (norm_sub_le ..).trans (by linarith [show ‖y-plus*b‖≤sz y b from le_max_left ..,show ‖y-minus*b‖≤sz y b from le_max_right ..])
  rw[norm_mul,gap] at h;nlinarith [mul_le_mul_of_nonneg_right qbox.1.le (norm_nonneg b)]
lemma cur_le(y b:ℂ):‖y‖≤4*sz y b:=by
  have h:=norm_add_le (y-plus*b) (plus*b);rw[sub_add_cancel,norm_mul,norm_plus] at h
  have b0:=mul_le_mul qbox.2.le (prev_le y b) (norm_nonneg _) (by norm_num)
  nlinarith [show ‖y-plus*b‖≤sz y b from le_max_left ..,sz_pos y b]
lemma comp{A B l r y b:ℂ}(sum:l+r=1)(prod:l*r=1/3):
 A*y+B*b-l*y=r*(y-l*b)+((A-1)*y+(B+1/3)*b):=by
  linear_combination (norm:=ring) -y*sum+b*prod
lemma sr{A B:ℂ}(y b:ℂ):
 sz (A*y+B*b) y≤(q+4*(‖A-1‖+‖B+1/3‖))*sz y b:=by
  have err:‖(A-1)*y+(B+1/3)*b‖≤4*(‖A-1‖+‖B+1/3‖)*sz y b:=by
    apply (norm_add_le ..).trans;rw[norm_mul,norm_mul]
    calc _≤‖A-1‖*(4*sz y b)+‖B+1/3‖*(4*sz y b):=add_le_add (mul_le_mul_of_nonneg_left (cur_le y b) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (prev_le y b) (norm_nonneg _))
         _=_:=by ring
  have go(l r:ℂ)(sm:l+r=1)(pr:l*r=1/3)(no:‖r‖=q)(c:‖y-l*b‖≤sz y b):
   ‖A*y+B*b-l*y‖≤(q+4*(‖A-1‖+‖B+1/3‖))*sz y b:=by
    rw[comp sm pr];apply (norm_add_le ..).trans;rw[norm_mul,no]
    exact (add_le_add (mul_le_mul_of_nonneg_left c qp.le) err).trans_eq (by ring)
  exact max_le (go plus minus roots_sum roots_product norm_minus (le_max_left ..))
    (go minus plus ((add_comm ..).trans roots_sum) ((mul_comm ..).trans roots_product) norm_plus (le_max_right ..))
def energy(s K:ℂ)(n:ℕ):=sz (a s K n) (prev s K n)
lemma growth{s K:ℂ}(w:Window s K)(n:ℕ):
 energy s K (n+1)≤(q+4*(8/((n:ℝ)+1)+4/((n:ℝ)+1)))*energy s K n:=by
  unfold energy;rw[prevS,step]
  apply (sr ..).trans;apply mul_le_mul_of_nonneg_right _ (sz_pos ..)
  have ht:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (ca_error w ht) (cb_error w ht)) (show (0:ℝ)≤4 by norm_num))
lemma coarse{s K:ℂ}(w:Window s K)(n:ℕ):energy s K (n+1)≤50*energy s K n:=by
  apply (growth w n).trans;apply mul_le_mul_of_nonneg_right _ (sz_pos ..)
  have h:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have k₁:=div_le_self (show 0≤(8:ℝ) by norm_num) h;have k₂:=div_le_self (show 0≤(4:ℝ) by norm_num) h
  linarith [qbox.2]
lemma fine{s K:ℂ}(w:Window s K){n:ℕ}(hn:256≤n):energy s K (n+1)≤(7/8)*energy s K n:=by
  apply (growth w n).trans;apply mul_le_mul_of_nonneg_right _ (sz_pos ..)
  have h:(256:ℝ)≤n:=by exact_mod_cast hn
  have a:8/((n:ℝ)+1)≤1/32:=by apply (div_le_iff₀ (by positivity)).2;linarith
  have b:4/((n:ℝ)+1)≤1/64:=by apply (div_le_iff₀ (by positivity)).2;linarith
  linarith [qbox.2]
lemma uniform_energy{s K:ℂ}(w:Window s K)(n:ℕ):energy s K n≤(64:ℝ)^(min n 256)*(7/8)^n:=by
  induction n with
  | zero=>norm_num [energy,sz]
  | succ n ih=>
    by_cases sm:n<256
    · rw[min_eq_left (show n+1≤256 by omega),pow_succ,pow_succ]
      rw[min_eq_left sm.le] at ih
      have h:=mul_le_mul_of_nonneg_left ih (show 0≤(50:ℝ) by norm_num)
      apply (coarse w n).trans;apply h.trans
      nlinarith [mul_nonneg (show 0≤(64:ℝ)^n by positivity) (show 0≤(7/8:ℝ)^n by positivity)]
    · have h:256≤n:=by omega
      rw[min_eq_right h] at ih
      rw[min_eq_right (show 256≤n+1 by omega),pow_succ]
      exact (fine w h).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
def C:ℝ:=4*(64:ℝ)^256
lemma Cpos:0<C:=by unfold C;positivity
theorem uniform_decay{s K:ℂ}(w:Window s K)(n:ℕ):‖a s K n‖≤C*(7/8)^n:=by
  apply (cur_le _ (prev s K n)).trans;unfold C
  have l:energy s K n≤(64:ℝ)^256*(7/8)^n:=(uniform_energy w n).trans (by gcongr <;> first|norm_num|apply min_le_right)
  exact (mul_le_mul_of_nonneg_left l (show 0≤(4:ℝ) by norm_num)).trans_eq (by ring)
end AdS4CFT3.Planar.Hor.Frob
