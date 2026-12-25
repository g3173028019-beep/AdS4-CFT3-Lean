import AdS4CFT3.MellinContactPhysicalBetaProfile
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Endpoint Euler summation for the signed AdS₄ pole families

The beta density is represented through the logistic coordinate, so
no endpoint values or branch conventions enter the interchange.
The real numerator parameter may be negative, as in the genuinely
signed 2345 s-channel. Absolute summability of that row is supplied
by the actual radial estimate, not nonnegativity of mixed products.
-/
namespace AdS4CFT3.MellinBPSFlatEulerSum
open Real MeasureTheory Filter
open scoped Topology
open MellinContactPhysicalBetaProfile (h h_int)
noncomputable section

def bin (a:ℝ) (m:ℕ):ℝ:=Ring.choose (a+m-1) m
def beta (a b:ℝ):ℝ:=Gamma a*Gamma b/Gamma (a+b)
def weight (a b v:ℝ) (m:ℕ):ℝ:=bin a m*beta (b+m) v/beta b v

theorem beta_positive {b v:ℝ} (hb:0<b) (hv:0<v):0<beta b v:=
  div_pos (mul_pos (Gamma_pos_of_pos hb) (Gamma_pos_of_pos hv)) (Gamma_pos_of_pos (by positivity))

theorem beta_step {b v:ℝ} (hb:0<b) (hv:0<v):beta (b+1) v=beta b v*b/(b+v):=by
  unfold beta
  rw [Gamma_add_one hb.ne',show b+1+v=b+v+1 by ring,Gamma_add_one (show b+v≠0 by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem bin_step (a:ℝ) (m:ℕ):bin a (m+1)*((m:ℝ)+1)=bin a m*(a+m):=by
  have X:=Ring.choose_smul_choose (a+(m:ℝ)) (n:=m+1) (k:=1) (by omega)
  simp only [Nat.choose_one_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    Ring.choose_one_right,Nat.add_sub_cancel] at X
  unfold bin;push_cast
  rw [show a+((m:ℝ)+1)-1=a+m by ring]
  linear_combination X

theorem initial {b v:ℝ} (a:ℝ) (hb:0<b) (hv:0<v):weight a b v 0=1:=by
  simp [weight,bin,Ring.choose_zero_right,(beta_positive hb hv).ne']

theorem step {b v:ℝ} (a:ℝ) (hb:0<b) (hv:0<v) (m:ℕ):
    weight a b v (m+1)=weight a b v m*((a+m)*(b+m))/(((m:ℝ)+1)*(b+v+m)):=by
  have bm:0<b+(m:ℝ):=by positivity
  have M:((m:ℝ)+1)≠0:=by positivity
  have B:=bin_step a m
  unfold weight;push_cast
  rw [show b+((m:ℝ)+1)=(b+m)+1 by ring,beta_step bm hv]
  have Z: beta b v≠0:=(beta_positive hb hv).ne'
  have W:b+(m:ℝ)+v≠0:=by positivity
  rw [show b+v+(m:ℝ)=b+m+v by ring]
  have D:bin a (m+1)=bin a m*(a+m)/((m:ℝ)+1):=(eq_div_iff M).mpr B
  rw [D]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem series_at {t:ℝ} (ht:0<t) (h1:t<1) (a:ℝ):
    HasSum (fun n:ℕ=>bin a n*t^n) (1/(1-t)^a):=by
  have ball:t∈Metric.eball (0:ℝ) 1:=by
    simpa [Metric.mem_eball,edist_zero_right,Real.norm_eq_abs,abs_of_pos ht,
      edist_dist,dist_zero_right] using h1
  have S:=(Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub ball
  simpa only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,bin] using S

theorem sigmoid_shift (b v x:ℝ) (m:ℕ):
    h (b+m) v x=h b v x*(sigmoid x)^m:=by
  unfold h;rw [rpow_add (sigmoid_pos _),rpow_natCast];ring

theorem weighted_sum (a b v x:ℝ):HasSum
    (fun m:ℕ=>bin a m*h (b+m) v x) (h b (v-a) x):=by
  have S:=(series_at (sigmoid_pos x) (sigmoid_lt_one x) a).mul_left (h b v x)
  convert S using 1
  · funext n;rw [sigmoid_shift];ring
  · unfold h;rw [rpow_sub (sub_pos.mpr (sigmoid_lt_one _))];ring

/-- No conditional sum has been exchanged with the integral. The
assumption is precisely the independently proved absolute convergence
of a concrete original radial sequence after its unit normalization. -/
theorem endpoint {a b v:ℝ} (hb:0<b) (hv:0<v) (hva:a<v)
    (L:Summable (fun m=>|weight a b v m|)):
    HasSum (weight a b v) (beta b (v-a)/beta b v):=by
  let F (m:ℕ) (x:ℝ):=bin a m*h (b+m) v x
  have I (m:ℕ):Integrable (F m):=(h_int (by positivity:0<b+(m:ℝ)) hv).const_mul _
  have X (m:ℕ):(∫x,F m x)=bin a m*beta (b+m) v:=by
    simp only [F,integral_const_mul,MellinContactPhysicalBetaProfile.mass (by positivity:0<b+(m:ℝ)) hv,beta]
  have Y (m:ℕ):(∫x,‖F m x‖)=|weight a b v m| *beta b v:=by
    have H (x:ℝ):0≤h (b+m) v x:=
      mul_nonneg (rpow_nonneg (sigmoid_pos _).le _) (rpow_nonneg (sub_pos.mpr (sigmoid_lt_one _)).le _)
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (H _),integral_const_mul,
      MellinContactPhysicalBetaProfile.mass (by positivity:0<b+(m:ℝ)) hv]
    unfold weight
    rw [abs_div,abs_mul,abs_of_pos (beta_positive (by positivity) hv),abs_of_pos (beta_positive hb hv),
      div_mul_cancel₀ _ (beta_positive hb hv).ne']
    rfl
  have SL:Summable (fun m=>∫x,‖F m x‖):=by simpa only [Y] using L.mul_right (beta b v)
  have H:=hasSum_integral_of_summable_integral_norm I SL
  have D:(fun x=>∑'m,F m x)=h b (v-a):=funext (fun x=>(weighted_sum a b v x).tsum_eq)
  rw [D,MellinContactPhysicalBetaProfile.mass hb (sub_pos.mpr hva)] at H
  unfold weight
  simpa only [X,beta] using H.div_const (beta b v)

end
end AdS4CFT3.MellinBPSFlatEulerSum
