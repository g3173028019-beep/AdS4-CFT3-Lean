import AdS4CFT3.MellinKKPhaseFold
/-! # Eleven-dimensional phase-space angular law from the finite KK cut

With internal p=2,4,…,τ at k=2, set x=(p+1)/(τ+1). The normalized
R⁴|R⁴ contribution converges against any continuous test function to
the density 256/(5π) x⁶√(1−x²) dx on [0,1]. This is derived from the
finite-radius cut, not imposed by a bulk flat-space ansatz. -/
namespace AdS4CFT3.MellinKKPhaseLimit
open Filter Finset Real MellinKKPhaseBernstein MellinKKPhaseFold
open scoped Topology unitInterval
noncomputable section
theorem growth:Tendsto N atTop atTop:=by
  refine tendsto_atTop.2 (fun n=>?_)
  filter_upwards [eventually_ge_atTop n] with m h;unfold N;omega
theorem growR:Tendsto (fun m=>(N m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp growth
theorem inverse:Tendsto (fun m=>(N m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp growR
theorem factors:Tendsto factor atTop (𝓝 (5/64:ℝ)):=by
  change Tendsto (fun m=>factor m) _ _
  simp_rw [format,div_eq_mul_inv]
  have z (v:ℝ):Tendsto (fun m=>v*(N m:ℝ)⁻¹) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=v)).mul inverse
  have t₁:=(tendsto_const_nhds (x:=(1:ℝ))).sub (z 2)
  have t₂:=(tendsto_const_nhds (x:=(1:ℝ))).sub (z 1)
  have t₃:=(tendsto_const_nhds (x:=(1:ℝ))).add (z 3)
  have t₄:=(tendsto_const_nhds (x:=(1:ℝ))).add (z 4)
  have t₅:=(tendsto_const_nhds (x:=(1:ℝ))).add (z 5)
  simpa [div_eq_mul_inv] using ((((((tendsto_const_nhds (x:=(5/64:ℝ))).mul t₁).mul t₂).mul t₃).mul t₄).mul t₅)
theorem raw (f:C(ℝ,ℝ)):Tendsto (fun m=>combo m f) atTop (𝓝 (8/π*integ (obs 6 f))):=by
  have w (r:ℕ):Tendsto (fun m=>discrete (N m) (obs r f)) atTop (𝓝 (8/π*integ (obs r f))):=(weak _).comp growth
  have a:Tendsto (fun m=>5/(N m:ℝ)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using (tendsto_const_nhds (x:=(5:ℝ))).mul (inverse.pow 2)
  have b:Tendsto (fun m=>4/(N m:ℝ)^4) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using (tendsto_const_nhds (x:=(4:ℝ))).mul (inverse.pow 4)
  simpa only [combo,zero_mul,sub_zero,add_zero] using ((w 6).sub (a.mul (w 4))).add (b.mul (w 2))
def law (f:C(ℝ,ℝ)):ℝ:=256/(5*π)*(∫x in (0:ℝ)..1,x^6*sqrt (1-x^2)*f x)
theorem change_var (f:C(ℝ,ℝ)):integ (obs 6 f)=(1/2:ℝ)*(∫x in (0:ℝ)..1,x^6*sqrt (1-x^2)*f x):=by
  let F:ℝ→ℝ:=fun t=>kernel t*|2*t-1|^6*f |2*t-1|
  let g:ℝ→ℝ:=fun x=>x^6*sqrt (1-x^2)*f x
  have hF:Continuous F:=by unfold F kernel;fun_prop
  have val:integ (obs 6 f)=∫t in (0:ℝ)..1,F t:=by
    apply intervalIntegral.integral_congr;intro t ht
    have h:t∈Set.Icc (0:ℝ) 1:=by simpa using ht
    change kernel t*(|2*(clamp t:ℝ)-1|^6*f |2*(clamp t:ℝ)-1|)=_
    rw [clampp h];dsimp only [F];ring
  have refl (t:ℝ):F (1-t)=F t:=by
    dsimp only [F,kernel];rw [show 1-(1-t)=t by ring,show 2*(1-t)-1= -(2*t-1) by ring,abs_neg];ring
  have left: (∫t in (0:ℝ)..1/2,F t)=∫t in (1/2:ℝ)..1,F t:=by
    have t:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=1/2) F 1
    simp only [refl] at t;convert t using 1 <;>norm_num
  have subst: (∫t in (1/2:ℝ)..1,g (2*t-1))=(1/2:ℝ)*∫x in (0:ℝ)..1,g x:=by
    convert (intervalIntegral.integral_comp_mul_add (a:=1/2) (b:=1) g (by norm_num: (2:ℝ)≠0) (-1)) using 1 <;>norm_num [sub_eq_add_neg]
  have right : (∫t in (1/2:ℝ)..1,F t)=1/2*(∫t in (1/2:ℝ)..1,g (2*t-1)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro t ht
    have h:t∈Set.Icc (1/2:ℝ) 1:=by rw [Set.uIcc_of_le (by norm_num)] at ht;exact ht
    have s:0≤2*t-1:=by linarith [h.1]
    have w:sqrt (1-(2*t-1)^2)=2*(sqrt t*sqrt (1-t)):=by
      rw [show 1-(2*t-1)^2=4*(t*(1-t)) by ring,sqrt_mul (by norm_num:0≤(4:ℝ)),
        sqrt_mul (by linarith[h.1]:0≤t)];norm_num
    dsimp only [F,g,kernel];rw [abs_of_nonneg s,w];ring
  rw [val,←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 (1/2)) (hF.intervalIntegrable (1/2) 1),left,right,subst];dsimp [g];ring
theorem phase_space (f:C(ℝ,ℝ)):
    Tendsto (fun m=>physical m f) atTop (𝓝 (law f)):=by
  simp only [ratio]
  have w:8/π*integ (obs 6 f)/(5/64)=law f:=by rw [change_var];unfold law;ring
  rw [←w];exact (raw f).div factors (by norm_num)
#print axioms phase_space
end
end AdS4CFT3.MellinKKPhaseLimit
