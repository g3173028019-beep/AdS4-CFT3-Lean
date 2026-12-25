import AdS4CFT3.TwistedVacuumCell
/-! # Quadratic window probe and microscopic Gram surplus
For a finite particle cloud in a macroscopic cell, the sharp integrated
interaction does not merely bound its count. Any excess of the quadratic
local pair probe over the constant-density count costs positive energy
whenever the physical angular curvature has a lower bound on that window. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set MeasureTheory
def probe (R s:ℝ):ℝ:=∫t in (0:ℝ)..R,overlap t s
def probeMoment (R:ℝ):ℝ:=R^3/3
theorem probe_eval {R s:ℝ}(Rp:0≤R)(sp:0≤s):probe R s=(max (R-s) 0)^2/2:=by
  unfold probe overlap
  by_cases h:s≤R
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have ct:Continuous (fun t:ℝ=>max (t-s) 0):=by fun_prop
    rw [←intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable 0 s) (ct.intervalIntegrable s R)]
    have a:(∫t in (0:ℝ)..s,max (t-s) 0)=0:=by
      have eq:(∫t in (0:ℝ)..s,max (t-s) 0)=∫t in (0:ℝ)..s,(0:ℝ):=by apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le sp] at ht;exact max_eq_right (sub_nonpos.mpr ht.2)
      rw [eq];simp
    have b:(∫t in s..R,max (t-s) 0)=∫t in s..R,(t-s):=by apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le h] at ht;exact max_eq_left (sub_nonneg.mpr ht.1)
    rw [a,b,zero_add,intervalIntegral.integral_sub (f:=fun t:ℝ=>t) (g:=fun _:ℝ=>s) (continuous_id.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),integral_id,intervalIntegral.integral_const];simp only [smul_eq_mul];ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))];simp only [zero_pow (by decide:2≠0),zero_div]
    have eq:(∫t in (0:ℝ)..R,max (t-s) 0)=∫t in (0:ℝ)..R,(0:ℝ):=by apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le Rp] at ht;exact max_eq_right (sub_nonpos.mpr (ht.2.trans (le_of_not_ge h)))
    rw [eq];simp
theorem probe_nonneg {R s:ℝ}(hR:0≤R)(hs:0≤s):0≤probe R s:=by rw [probe_eval hR hs];positivity
theorem probe_moment (R:ℝ):(∫t in (0:ℝ)..R,t^2)=probeMoment R:=by unfold probeMoment;rw [integral_pow];norm_num
def cellRef {ι:Type*}(J:Finset ι)(W T:ℝ):ℝ:=(J.card:ℝ)^2/(W+T)
def overlapSum {ι:Type*}(J:Finset ι)(x:ι→ℝ)(t:ℝ):ℝ:=∑i∈J,∑j∈J,overlap t |x i-x j|
def probeSum {ι:Type*}(J:Finset ι)(x:ι→ℝ)(R:ℝ):ℝ:=∑i∈J,∑j∈J,probe R |x i-x j|
theorem overlap_cont {ι:Type*}(J:Finset ι)(x:ι→ℝ):Continuous (overlapSum J x):=by unfold overlapSum overlap;fun_prop
theorem overlap_integral {ι:Type*}(J:Finset ι)(x:ι→ℝ)(R:ℝ):(∫t in (0:ℝ)..R,overlapSum J x t)=probeSum J x R:=by
  have cv(i j:ι):Continuous (fun t=>overlap t |x i-x j|):=by unfold overlap;fun_prop
  have cc(i:ι):Continuous (fun t=>∑j∈J,overlap t |x i-x j|):=continuous_finsetSum _ (fun j _=>cv i j)
  unfold overlapSum probeSum probe;rw [intervalIntegral.integral_finsetSum (fun i _=>(cc i).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(cv _ j).intervalIntegrable ..)]
theorem window_ref {ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T t:ℝ}(w0:0≤W)(t0:0<t)(big:t≤T)(cell:∀i∈J,x i∈Set.Icc u (u+W)):
    cellRef J W T*t^2≤overlapSum J x t:=by
  have d:0<W+T:=by linarith
  have ref:=window_cell_bound J x w0 t0 cell
  have z:0≤overlapSum J x t:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>le_max_right .. 
  have mul: (W+t)*overlapSum J x t≤(W+T)*overlapSum J x t:=mul_le_mul_of_nonneg_right (by linarith) z
  unfold cellRef;rw [div_mul_eq_mul_div,div_le_iff₀ d];change _≤overlapSum J x t*(W+T)
  change _≤(W+t)*overlapSum J x t at ref;nlinarith only [ref,mul]
theorem probe_ref {ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T R:ℝ}(w0:0≤W)(r0:0<R)(big:R≤T)(cell:∀i∈J,x i∈Set.Icc u (u+W)):
    cellRef J W T*probeMoment R≤probeSum J x R:=by
  have cp:Continuous (fun t:ℝ=>cellRef J W T*t^2):=by fun_prop
  have H:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) r0.le (cp.intervalIntegrable 0 R) ((overlap_cont J x).intervalIntegrable 0 R)
    (fun t ht=>window_ref J x w0 ht.1 (ht.2.le.trans big) cell)
  rwa [intervalIntegral.integral_const_mul,probe_moment,overlap_integral] at H
theorem gram_surplus {ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T R a k:ℝ}(w0:0≤W)(r0:0<R)(big:R≤T)(ha:angle a)
    (floor:∀t∈Set.Icc 0 R,k≤pureK t a)(cell:∀i∈J,x i∈Set.Icc u (u+W)):
    cellRef J W T*(2*pairMass a-tailErr T)+k*(probeSum J x R-cellRef J W T*probeMoment R)≤∑i∈J,∑j∈J,potential |x i-x j| a:=by
  let C:=cellRef J W T;let f:=fun t:ℝ=>overlapSum J x t-C*t^2
  have cc:0≤C:=div_nonneg (sq_nonneg _) (by linarith)
  have cv:Continuous f:=(overlap_cont J x).sub (continuous_const.mul (continuous_id.pow 2))
  have sk:=pure_cont ha
  have dcv:Continuous (fun t=>f t*pureK t a):=cv.mul sk
  have H: k*(∫t in (0:ℝ)..R,f t)≤∫t in (0:ℝ)..T,f t*pureK t a:=by
    have lo:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) r0.le ((cv.mul_const k).intervalIntegrable 0 R) (dcv.intervalIntegrable 0 R)
      (fun t ht=>mul_le_mul_of_nonneg_left (floor t ⟨ht.1.le,ht.2.le⟩) (sub_nonneg.mpr (window_ref J x w0 ht.1 (ht.2.le.trans big) cell)))
    rw [intervalIntegral.integral_mul_const] at lo
    have right:0≤∫t in R..T,f t*pureK t a:=intervalIntegral.integral_nonneg big (fun t ht=>mul_nonneg (sub_nonneg.mpr (window_ref J x w0 (r0.trans_le ht.1) ht.2 cell)) (pure_pos t ha).le)
    rw [←intervalIntegral.integral_add_adjacent_intervals (dcv.intervalIntegrable 0 R) (dcv.intervalIntegrable R T)];linarith
  have cp:Continuous (fun t:ℝ=>t^2*pureK t a):=(continuous_id.pow 2).mul sk
  have rp:Continuous (fun t=>overlapSum J x t*pureK t a):=(overlap_cont J x).mul sk
  have ei:(∫t in (0:ℝ)..T,f t*pureK t a)=(∫t in (0:ℝ)..T,overlapSum J x t*pureK t a)-C*truncatedMass T a:=by
    have e(t:ℝ):f t*pureK t a=overlapSum J x t*pureK t a-C*(t^2*pureK t a):=by unfold f;ring
    simp_rw [e];rw [intervalIntegral.integral_sub (f:=fun t=>overlapSum J x t*pureK t a) (g:=fun t=>C*(t^2*pureK t a)) (rp.intervalIntegrable ..) ((continuous_const.mul cp).intervalIntegrable ..),intervalIntegral.integral_const_mul];rfl
  have fi:(∫t in (0:ℝ)..R,f t)=probeSum J x R-C*probeMoment R:=by unfold f;rw [intervalIntegral.integral_sub (f:=overlapSum J x) (g:=fun t:ℝ=>C*t^2) ((overlap_cont J x).intervalIntegrable ..) ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..),intervalIntegral.integral_const_mul,probe_moment,overlap_integral]
  rw [ei,fi] at H
  have p: (∫t in (0:ℝ)..T,overlapSum J x t*pureK t a)≤∑i∈J,∑j∈J,potential |x i-x j| a:=by
    have cm(i j:ι):Continuous (fun t=>overlap t |x i-x j| *pureK t a):=by apply Continuous.mul _ sk;unfold overlap;fun_prop
    have cr(i:ι):Continuous (fun t=>∑j∈J,overlap t |x i-x j| *pureK t a):=continuous_finsetSum _ (fun j _=>cm i j)
    unfold overlapSum;simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun i _=>(cr i).intervalIntegrable ..)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(cm _ j).intervalIntegrable ..)]
    exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>curvature_kernel_lower (abs_nonneg _) (r0.le.trans big) ha))
  have b:=mul_le_mul_of_nonneg_left (truncated_mass_lower (r0.le.trans big) ha) cc
  change C*(2*pairMass a-tailErr T)+k*(probeSum J x R-C*probeMoment R)≤_;linarith
#print axioms gram_surplus
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

