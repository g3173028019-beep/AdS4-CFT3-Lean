import AdS4CFT3.RenyiDiskFourier
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
/-! # Exactly regulated smooth-corner logarithm and cutoff constant
The algebraic cutoff is the physical mode sum of the one-cusp circle,
after factoring out C_D/[12(q−1)]. Its log coefficient is independent
of the displayed finite constant; that constant is specific to this cutoff. -/
noncomputable section
namespace AdS4CFT3.Renyi.Corner
open Real Filter Set
open scoped Topology
def kernel(x:ℝ):=16*x*(x^2-1)/(4*x^2-1)^2
def S(N:ℕ):=∑n∈Finset.range N,kernel (n+1)
def harm(n:ℕ):ℝ:=((harmonic n:ℚ):ℝ)
lemma fractions {x:ℝ}(h:1≤x):kernel x=1/(2*x-1)+1/(2*x+1)-(3/2)*(1/(2*x-1)^2-1/(2*x+1)^2):=by
  unfold kernel;set a:=2*x-1 with ea;set b:=2*x+1 with eb
  rw [show 4*x^2-1=a*b by rw [ea,eb];ring]
  have az:a≠0:=by rw [ea];linarith
  have bz:b≠0:=by rw [eb];linarith
  field_simp [az,bz];rw [ea,eb];ring
lemma harm_step(n:ℕ):harm (n+1)=harm n+1/((n:ℝ)+1):=by simp [harm,harmonic_succ]
theorem exact_cutoff(n:ℕ):S n=2*harm (2*n)-harm n-5/2+1/(2*(n:ℝ)+1)+(3/2)/(2*(n:ℝ)+1)^2:=by
  induction n with
  | zero=>norm_num [S,harm]
  | succ n ih=>
    have h:S (n+1)=S n+kernel ((n:ℝ)+1):=Finset.sum_range_succ ..
    rw [h,ih,fractions (show 1≤(n:ℝ)+1 by linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n])]
    rw [show 2*(n+1)=(2*n+1)+1 by omega,harm_step (2*n+1),harm_step (2*n),harm_step n]
    push_cast
    have p:0≤(n:ℝ):=Nat.cast_nonneg _
    ring_nf
    field_simp (disch:=positivity) <;> ring
theorem log_offset:Tendsto (fun n:ℕ=>S n-log n) atTop (𝓝 (eulerMascheroniConstant+2*log 2-5/2)):=by
  let R:=fun n:ℕ=>harm n-log n
  have A:Tendsto R atTop (𝓝 eulerMascheroniConstant):=tendsto_harmonic_sub_log
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr;intro k;filter_upwards [eventually_ge_atTop k] with n hn;omega
  have d:Tendsto (fun n:ℕ=>1/(2*(n:ℝ)+1)) atTop (𝓝 0):=by
    simpa [Function.comp_def,Nat.cast_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp twice
  have L:=((((A.comp twice).const_mul 2).sub A).add_const (2*log 2-5/2)).add d
  have k:=L.add ((d.pow 2).const_mul (3/2))
  have val:2*eulerMascheroniConstant-eulerMascheroniConstant+(2*log 2-5/2)+0+(3/2:ℝ)*0^2=
      eulerMascheroniConstant+2*log 2-5/2:=by ring
  rw [val] at k;apply k.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have z:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  change 2*(harm (2*n)-log ((2*n:ℕ):ℝ))-(harm n-log (n:ℝ))+(2*log 2-5/2)+1/(2*(n:ℝ)+1)+(3/2)*(1/(2*(n:ℝ)+1))^2=S n-log (n:ℝ)
  rw [exact_cutoff,Nat.cast_mul,Real.log_mul (by norm_num) z,div_pow];push_cast;ring
theorem log_coefficient:Tendsto (fun n:ℕ=>S n/log n) atTop (𝓝 1):=by
  have h:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have k:=log_offset.mul (tendsto_inv_atTop_zero.comp h);rw [mul_zero] at k
  have a:=k.const_add 1;rw [add_zero] at a
  apply a.congr';filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  change 1+(S n-log (n:ℝ))*(log (n:ℝ))⁻¹=S n/log (n:ℝ)
  field_simp [(show log (n:ℝ)≠0 from ne_of_gt hn)] <;> ring
end AdS4CFT3.Renyi.Corner
