import AdS4CFT3.MellinContactPhysicalBetaProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Small-U control from the positive real D̄ Schwinger radial kernel

In the log Schwinger ratio t, the radial Mellin convolution of the
two identical-pair Euler beta factors is
Γ(a)Γ(b)∫σ(t)^a σ(log r−t)^b dt. It is symmetric in the two
indices by a genuine change of variables and contains no U-contour
remainder. For b=k+1, dividing by r gives a profile bounded above
by the integrable beta weight h(a−1,1) for every k and all r>0.
This result concerns the positive Euler representation; identifying
its transform with all six D̄ gamma factors is a separate theorem.
-/
namespace AdS4CFT3.MellinProtectedDbarPositiveRadial
open Real Set Filter MeasureTheory
open scoped Topology
open MellinContactPhysicalBetaProfile (h h_int mass)
noncomputable section
def original (a b r:ℝ):ℝ:=Gamma a*Gamma b*(∫t,(sigmoid t)^a*(sigmoid (log r-t))^b)
def profile (a:ℝ) (k:ℕ) (r t:ℝ):ℝ:=(sigmoid t)^a/(r+exp t)*(r/(r+exp t))^k
def line (a:ℝ) (k:ℕ) (r:ℝ):=∫t,profile a k r t
def leading (a:ℝ) (k:ℕ):ℝ:=if k=0 then Gamma (a-1)/Gamma a else 0

theorem symmetry (a b r:ℝ):original a b r=original b a r:=by
  let f:ℝ→ℝ:=fun u=>(sigmoid u)^b*(sigmoid (log r-u))^a
  have linear:(∫t:ℝ,(sigmoid t)^a*(sigmoid (log r-t))^b)=∫u:ℝ,f u:=by
    calc _=∫t:ℝ,f (log r-t):=by
           apply integral_congr_ae
           exact .of_forall (fun t=>by dsimp [f];rw [sub_sub_cancel];exact mul_comm _ _)
         _=_:=integral_sub_left_eq_self f volume (log r)
  unfold original
  rw [linear,mul_comm (Gamma a) (Gamma b)]

theorem local_sigmoid {r:ℝ} (hr:0<r) (t:ℝ):sigmoid (log r-t)=r/(r+exp t):=by
  rw [sigmoid_def,show -(log r-t)=t+(-log r) by ring,exp_add,exp_neg,exp_log hr]
  field_simp [hr.ne'] <;> ring

theorem from_original {r:ℝ} (hr:0<r) (a:ℝ) (k:ℕ):
    original a (k+1) r/r=Gamma a*Gamma (k+1)*line a k r:=by
  unfold original line
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast;rfl]
  simp_rw [rpow_natCast,local_sigmoid hr]
  have E:(∫t:ℝ,(sigmoid t)^a*(r/(r+exp t))^(k+1))=r*(∫t,profile a k r t):=by
    rw [←integral_const_mul]
    apply integral_congr_ae (.of_forall ?_);intro t
    unfold profile;rw [pow_succ];ring
  rw [E];field_simp [hr.ne']

theorem envelope (a t:ℝ):(sigmoid t)^a/exp t=h (a-1) 1 t:=by
  have X:sigmoid t/exp t=1-sigmoid t:=by
    rw [div_eq_mul_inv,←exp_neg,sigmoid_mul_rexp_neg,sigmoid_neg]
  rw [h,show a=(a-1)+1 by ring,rpow_add (sigmoid_pos _),rpow_one,←X]
  rw [show a-1+1-1=a-1 by ring,rpow_one];ring

theorem bounded {r:ℝ} (hr:0≤r) (a:ℝ) (k:ℕ) (t:ℝ):
    0≤profile a k r t ∧ profile a k r t≤h (a-1) 1 t:=by
  have pos:0<r+exp t:=add_pos_of_nonneg_of_pos hr (exp_pos _)
  have num:0≤(sigmoid t)^a:=rpow_nonneg (sigmoid_pos _).le _
  have small:r/(r+exp t)≤1:=(div_le_one pos).2 (le_add_of_nonneg_right (exp_pos _).le)
  have sq0:0≤r/(r+exp t):=div_nonneg hr pos.le
  have K:(r/(r+exp t))^k≤1:=pow_le_one₀ sq0 small
  unfold profile
  constructor
  · positivity
  · rw [←envelope]
    exact (mul_le_of_le_one_right (div_nonneg num pos.le) K).trans
      (div_le_div_of_nonneg_left num (exp_pos _) (le_add_of_nonneg_left hr))

theorem continuous_pos {r:ℝ} (hr:0≤r) (a:ℝ) (k:ℕ):Continuous (profile a k r):=by
  unfold profile
  exact ((continuous_sigmoid.rpow_const (fun x=>Or.inl (sigmoid_pos x).ne')).div
    (continuous_const.add continuous_exp) (fun x=>(add_pos_of_nonneg_of_pos hr (exp_pos _)).ne')).mul
      ((continuous_const.div (continuous_const.add continuous_exp)
        (fun x=>(add_pos_of_nonneg_of_pos hr (exp_pos _)).ne')).pow k)

theorem dominated {a:ℝ} (ha:1<a) (k:ℕ) {r:ℝ} (hr:0≤r):Integrable (profile a k r):=by
  apply (h_int (sub_pos.mpr ha) (by norm_num:0<(1:ℝ))).mono' (continuous_pos hr a k).aestronglyMeasurable
  filter_upwards with t;rw [Real.norm_of_nonneg (bounded hr a k t).1];exact (bounded hr a k t).2

theorem total (a:ℝ) (ha:1<a):(∫t,h (a-1) 1 t)=Gamma (a-1)/Gamma a:=by
  rw [mass (sub_pos.mpr ha) (by norm_num),Gamma_one,mul_one,sub_add_cancel]

theorem point (t a:ℝ) (k:ℕ):Tendsto (fun r=>profile a k r t) (𝓝[>] 0)
    (𝓝 (if k=0 then h (a-1) 1 t else 0)):=by
  have H:ContinuousAt (fun r:ℝ=>profile a k r t) 0:=by unfold profile;fun_prop (disch:=simp [exp_ne_zero])
  have F:=H.continuousWithinAt (s:=Ioi 0)
  rcases k with _|k
  · simpa only [profile,ite_true,pow_zero,mul_one,zero_add,envelope] using F.tendsto
  · simpa [profile] using F.tendsto

theorem small {a:ℝ} (ha:1<a) (k:ℕ):
    Tendsto (line a k) (𝓝[>] 0) (𝓝 (leading a k)):=by
  have E:(∫t:ℝ,if k=0 then h (a-1) 1 t else 0)=leading a k:=by
    by_cases e:k=0 <;> simp [e,leading,total a ha]
  rw [←E]
  unfold line
  apply tendsto_integral_filter_of_dominated_convergence (h (a-1) 1)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (continuous_pos (le_of_lt hr) a k).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards with t
    rw [Real.norm_of_nonneg (bounded (le_of_lt hr) a k t).1]
    exact (bounded (le_of_lt hr) a k t).2
  · exact h_int (sub_pos.mpr ha) (by norm_num)
  · exact .of_forall fun t=>point t a k

theorem control {a:ℝ} (ha:1<a) (k:ℕ) {r:ℝ} (hr:0≤r):
    0≤line a k r ∧ line a k r≤Gamma (a-1)/Gamma a:=by
  constructor
  · exact integral_nonneg fun t=>(bounded hr a k t).1
  · rw [←total a ha]
    exact integral_mono (dominated ha k hr) (h_int (sub_pos.mpr ha) (by norm_num))
      (fun t=>(bounded hr a k t).2)

#print axioms symmetry
#print axioms small
end
end AdS4CFT3.MellinProtectedDbarPositiveRadial
