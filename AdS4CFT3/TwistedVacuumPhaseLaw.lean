import AdS4CFT3.TwistedVacuumBulkAngle
import AdS4CFT3.TwistedVacuumWeakLaw
/-! # Global mean-square angular law for the actual unsquared Bethe equations
The genuine phases approach the clipped straight line when sampled at
their own solved radial positions. Weak radial selection removes the
outer two layers, where local angular curvature degenerates. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set Filter MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def fullAngleError {N:ℕ}(w:Point N):ℝ:=(∑i,(b (radialX w i)-apart w i)^2)/(N:ℝ)
def coreMask (n:ℕ)(x:ℝ):ℝ:=min 1 (max 0 (((n:ℝ)+1)*(Λ-|x|)-1))
def coreRadius (n:ℕ):ℝ:=Λ-1/((n:ℝ)+1)
theorem fullAngle_nonneg {N:ℕ}(w:Point N):0≤fullAngleError w:=div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
theorem coreMask_cont (n:ℕ):Continuous (coreMask n):=by unfold coreMask;fun_prop
theorem coreMask_unit (n:ℕ)(x:ℝ):coreMask n x∈Set.Icc 0 1:=⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
theorem coreMask_zero (n:ℕ){x:ℝ}(h:coreRadius n≤|x|):coreMask n x=0:=by
  have p:0<(n:ℝ)+1:=by positivity
  have d:Λ-|x|≤1/((n:ℝ)+1):=by unfold coreRadius at h;linarith
  have e:=(le_div_iff₀ p).1 d
  unfold coreMask;rw [max_eq_left (by linarith)];norm_num
theorem core_integral:Tendsto (fun n=>uniformAverage (coreMask n)) atTop (𝓝 1):=by
  have hz(x:ℝ)(hh:x∈Set.Ioo (-Λ) Λ):Tendsto (fun n:ℕ=>coreMask n x) atTop (𝓝 1):=by
    have xp:0<Λ-|x|:=sub_pos.mpr (abs_lt.mpr hh)
    have hc:Tendsto (fun n:ℕ=>((n:ℝ)+1)*(Λ-|x|)) atTop atTop:=(tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const xp
    apply tendsto_const_nhds.congr';filter_upwards [hc.eventually_ge_atTop 2] with n h
    unfold coreMask;rw [min_eq_left ((show (1:ℝ)≤((n:ℝ)+1)*(Λ-|x|)-1 by linarith).trans (le_max_right ..))]
  let μ:=volume.restrict (Set.Ico (0:ℝ) 1)
  have ae:∀ᵐ t ∂μ,t∈Set.Ioo (0:ℝ) 1:=by
    unfold μ;rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ:=volume) (a:=(0:ℝ)) (b:=1))];exact ae_restrict_mem measurableSet_Ioo
  rw [←uniform_one];apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _=>(1:ℝ))
  · exact .of_forall fun n=>((coreMask_cont n).comp quantile_cont).aestronglyMeasurable
  · exact .of_forall fun n=>.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (coreMask_unit n _).1];exact (coreMask_unit n _).2
  · exact integrableOn_const (by finiteness)
  · filter_upwards [ae] with t ht;exact hz _ (quantile_inside ht)
theorem outside_angle_cost {N:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(n:ℕ):
    fullAngleError w≤lineFit (coreRadius n) w+(Real.pi/2)^2*(1-radialAverage w (coreMask n)):=by
  let x:=radialX w;let a:=apart w;let d:=fun i=>(b (x i)-a i)^2;let K:=(Real.pi/2)^2
  have pp(i:Fin N):d i≤K:=by
    have v:=angles S i;have bb:=abs_le.mp (clipped_bound (x i))
    apply sq_le_sq.mpr
    apply (show |b (x i)-a i|≤Real.pi/2 by apply abs_le.mpr;constructor <;>linarith [v.1,v.2,bb.1,bb.2]).trans (le_abs_self _)
  have pt(i:Fin N):d i≤(if |x i|≤coreRadius n then d i else 0)+K*(1-coreMask n (x i)):=by
    split_ifs with h
    · dsimp only [K];linarith [mul_nonneg (sq_nonneg (Real.pi/2)) (sub_nonneg.mpr (coreMask_unit n (x i)).2)]
    · rw [coreMask_zero n (le_of_not_ge h),sub_zero,mul_one,zero_add];exact pp i
  have H:=sum_le_sum (s:=univ) (fun i _=>pt i)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  have np:0<(N:ℝ):=by exact_mod_cast hN
  unfold fullAngleError lineFit fitError radialAverage;apply (div_le_iff₀ np).2;apply H.trans_eq;field_simp [np.ne'] <;>ring
theorem actual_angular_profile (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>fullAngleError (w N)) atTop (𝓝 0):=by
  let K:=(Real.pi/2)^2
  have costL:Tendsto (fun n=>K*(1-uniformAverage (coreMask n))) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub core_integral).const_mul K
  have radlim:Tendsto coreRadius atTop (𝓝 Λ):=by
    have tiny:Tendsto (fun N:ℕ=>1/((N:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    change Tendsto (fun n:ℕ=>Λ-1/((n:ℝ)+1)) atTop (𝓝 Λ)
    simpa using (tendsto_const_nhds (x:=Λ)).sub tiny
  rw [Metric.tendsto_nhds];intro ε ep
  have hp:0<ε/4:=by positivity
  obtain ⟨n,rp,cheap⟩:=((radlim.eventually_const_lt L_pos).and (costL.eventually_lt_const hp)).exists
  have rr:coreRadius n<Λ:=by unfold coreRadius;linarith [show 0<1/((n:ℝ)+1) by positivity]
  have bulk:=bulk_angle_limit w S rp.le rr
  have R:=bounded_test_limit w S (coreMask n) (coreMask_cont n) (B:=1) (fun x=>by rw [abs_of_nonneg (coreMask_unit n x).1];exact (coreMask_unit n x).2)
  have upper:=((tendsto_const_nhds (x:=(1:ℝ))).sub R).const_mul K
  filter_upwards [bulk.eventually_lt_const hp,upper.eventually_lt_const (by linarith [cheap]:K*(1-uniformAverage (coreMask n))<ε/2),eventually_gt_atTop (0:ℕ)] with N bb cc np
  have e:=outside_angle_cost (S N) np n;change _≤lineFit (coreRadius n) (w N)+K*(1-radialAverage (w N) (coreMask n)) at e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (fullAngle_nonneg _)];linarith
theorem genuine_phase_profile:Tendsto (fun N=>(∑i,(b (rpart (genuineVacuum N) i/Real.sqrt N)-apart (genuineVacuum N) i)^2)/(N:ℝ)) atTop (𝓝 0):=actual_angular_profile genuineVacuum genuineVacuum_state
#print axioms genuine_phase_profile
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

