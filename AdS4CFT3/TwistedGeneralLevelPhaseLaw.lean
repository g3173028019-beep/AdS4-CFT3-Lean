import AdS4CFT3.TwistedGeneralLevelBulkAngle
import AdS4CFT3.TwistedVacuumPhaseLaw
/-! Global clipped angle profile for the genuine vacuum at every fixed level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set Filter MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelFullAngle {N:ℕ}(C:ℕ)(w:Point N):ℝ:=(∑i,(b (levelRadialX C w i)-apart w i)^2)/(N:ℝ)
theorem levelFullAngle_nonneg {N:ℕ}(C:ℕ)(w:Point N):0≤levelFullAngle C w:=div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
theorem level_outside_angle_cost {N C:ℕ}(cp:0<C){w:Point N}(S:State (levelTime C cp) w)(hN:0<N)(n:ℕ):
    levelFullAngle C w≤levelLineFit C (coreRadius n) w+(Real.pi/2)^2*(1-levelRadialAverage C w (coreMask n)):=by
  let x:=levelRadialX C w;let a:=apart w;let d:=fun i=>(b (x i)-a i)^2;let K:=(Real.pi/2)^2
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
  unfold levelFullAngle levelLineFit levelFitError levelRadialAverage;apply (div_le_iff₀ np).2;apply H.trans_eq;field_simp [np.ne'] <;>ring
theorem level_angular_profile (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)):
    Tendsto (fun N=>levelFullAngle C (w N)) atTop (𝓝 0):=by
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
  have bulk:=level_bulk_angle_limit C cp w S rp.le rr
  have R:=level_bounded_test_limit C cp w S (coreMask n) (coreMask_cont n) (B:=1) (fun x=>by rw [abs_of_nonneg (coreMask_unit n x).1];exact (coreMask_unit n x).2)
  have upper:=((tendsto_const_nhds (x:=(1:ℝ))).sub R).const_mul K
  filter_upwards [bulk.eventually_lt_const hp,upper.eventually_lt_const (by linarith [cheap]:K*(1-uniformAverage (coreMask n))<ε/2),eventually_gt_atTop (0:ℕ)] with N bb cc np
  have e:=level_outside_angle_cost cp (S N) np n;change _≤levelLineFit C (coreRadius n) (w N)+K*(1-levelRadialAverage C (w N) (coreMask n)) at e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (levelFullAngle_nonneg C _)];linarith

theorem genuine_level_angle_profile (C:ℕ)(cp:0<C):
    Tendsto (fun N=>levelFullAngle C (genuineLevelVacuum C cp N)) atTop (𝓝 0):=
  level_angular_profile C cp (genuineLevelVacuum C cp) (genuineLevelVacuum_state C cp)
#print axioms genuine_level_angle_profile
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
