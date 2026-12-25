import AdS4CFT3.DiskQESAngularRegularStrongEulerGreen

/-! # From actual compact periodic weak balance to strong local divergence

For either normal of the covariant disk, assume C³ local
momentum representatives and C² local right-hand side.
The actual weak chart equality against all C² periodic
tests supported away from both coordinate ends implies the
strong interior divergence. A genuine collar localization
of the momenta and source makes a smooth compact
squared-residual test possible. The sign is fixed by the
real Green formula. This common result is used for the
temporal and spatial coupled normal equations.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem regular_covariant_source_collar_contDiff {F : ℝ×ℝ→ℝ}
    (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    {b : ℝ→ℝ} (B : ContDiff ℝ 2 b) {a d : ℝ} (L : 0<a) (T : d<1)
    (K : ∀t∉Icc a d,b t=0):
    ContDiff ℝ 2 (fun x:ℝ×ℝ=>b x.1*F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases X:x.1∈Ioo (0:ℝ) 1
  · exact ((B.comp contDiff_fst).contDiffAt).mul (C x X)
  · have U:x.1∉Icc a d:=fun V=>X ⟨L.trans_le V.1,V.2.trans_lt T⟩
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds U] with y Y
    change y.1∉Icc a d at Y
    rw [K _ Y,zero_mul]

set_option maxHeartbeats 650000 in
theorem actual_covariant_local_distribution_strong {J K F : ℝ×ℝ→ℝ}
    (CJ : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 3 J x)
    (CK : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 3 K x)
    (CF : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    (PJ : CirclePeriodicGraph (compactChartGraph J)) (PK : CirclePeriodicGraph (compactChartGraph K))
    (PF : CirclePeriodicGraph (compactChartGraph F))
    (W : ∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ 2 ψ→CirclePeriodicGraph (compactChartGraph ψ)→
      ∀a b:ℝ,0<a→b<1→a≤b→(∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)→
        (∫x,J x*compactChartPartialR ψ x+K x*compactChartPartialA ψ x ∂diskMeasure)=∫x,F x*ψ x ∂diskMeasure)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (Q : φ∈Ioo (0:ℝ) (2*π)):
    deriv (fun s=>J (s,φ)) t+deriv (fun η=>K (t,η)) φ= -F (t,φ) := by
  let r:=min t (1-t)/8
  have R0:0<r:=div_pos (lt_min T.1 (sub_pos.mpr T.2)) (by norm_num)
  have R1:8*r≤t:=by unfold r;have B:=min_le_left t (1-t);linarith only [B]
  have R2:8*r≤1-t:=by unfold r;have B:=min_le_right t (1-t);linarith only [B]
  let b:ContDiffBump t:=⟨2*r,3*r,by positivity,by linarith only [R0]⟩
  let c:ContDiffBump t:=⟨r/2,r,by positivity,by linarith only [R0]⟩
  have BL:0<t-3*r:=by linarith only [R0,R1]
  have BR:t+3*r<1:=by linarith only [R0,R2]
  have BZ:∀s∉Icc (t-3*r) (t+3*r),b s=0:=by
    intro s S0
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    by_contra! B
    exact S0 ⟨by linarith only [(abs_lt.mp B).1],by linarith only [(abs_lt.mp B).2]⟩
  let J0:=fun x=>b x.1*J x
  let K0:=fun x=>b x.1*K x
  let F0:=fun x=>b x.1*F x
  have J3:ContDiff ℝ 3 J0:=regular_inverse_momentum_collar_contDiff CJ b.contDiff BL BR BZ
  have K3:ContDiff ℝ 3 K0:=regular_inverse_momentum_collar_contDiff CK b.contDiff BL BR BZ
  have F2:ContDiff ℝ 2 F0:=regular_covariant_source_collar_contDiff CF b.contDiff BL BR BZ
  have P1:CirclePeriodicGraph (compactChartGraph J0):=by
    intro s η;change b s*J (s,η+2*π)=b s*J (s,η)
    rw [show J (s,η+2*π)=J (s,η) from PJ s η]
  have P2:CirclePeriodicGraph (compactChartGraph K0):=by
    intro s η;change b s*K (s,η+2*π)=b s*K (s,η)
    rw [show K (s,η+2*π)=K (s,η) from PK s η]
  have P3:CirclePeriodicGraph (compactChartGraph F0):=by
    intro s η;change b s*F (s,η+2*π)=b s*F (s,η)
    rw [show F (s,η+2*π)=F (s,η) from PF s η]
  let f:=fun x=>F0 x+regularChartMomentumDivergence J0 K0 x
  have f2:ContDiff ℝ 2 f:=F2.add (regular_chart_momentum_div_contDiff J3 K3)
  have PD:=regular_chart_momentum_div_periodic J3 K3 P1 P2
  have Pf:CirclePeriodicGraph (compactChartGraph f):=by
    intro s η
    change F0 (s,η+2*π)+regularChartMomentumDivergence J0 K0 (s,η+2*π)=
      F0 (s,η)+regularChartMomentumDivergence J0 K0 (s,η)
    rw [show F0 (s,η+2*π)=F0 (s,η) from P3 s η,
      show regularChartMomentumDivergence J0 K0 (s,η+2*π)=regularChartMomentumDivergence J0 K0 (s,η) from PD s η]
  let ψ:=fun x=>c x.1*f x
  have Cψ:ContDiff ℝ 2 ψ:=(c.contDiff.comp contDiff_fst).mul f2
  have Pψ:CirclePeriodicGraph (compactChartGraph ψ):=by
    intro s η
    change c s*f (s,η+2*π)=c s*f (s,η)
    rw [show f (s,η+2*π)=f (s,η) from Pf s η]
  have SZ:∀x:ℝ×ℝ,x.1∉Icc (t-r) (t+r)→ψ x=0:=by
    intro x U
    have V:r≤dist x.1 t:=by
      rw [Real.dist_eq]
      by_contra! B
      exact U ⟨by linarith only [(abs_lt.mp B).1],by linarith only [(abs_lt.mp B).2]⟩
    unfold ψ;rw [c.zero_of_le_dist V,zero_mul]
  have L:0<t-r:=by linarith only [R0,R1]
  have B:t+r<1:=by linarith only [R0,R2]
  have W0:=W ψ Cψ Pψ (t-r) (t+r) L B (by linarith only [R0]) SZ
  have X:(∫x,J x*compactChartPartialR ψ x+K x*compactChartPartialA ψ x ∂diskMeasure)=
      ∫x,J0 x*compactChartPartialR ψ x+K0 x*compactChartPartialA ψ x ∂diskMeasure:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change J x*compactChartPartialR ψ x+K x*compactChartPartialA ψ x=J0 x*compactChartPartialR ψ x+K0 x*compactChartPartialA ψ x
      by_cases V:x.1∈Icc (t-r) (t+r)
      · have E:dist x.1 t≤2*r:=by
          rw [Real.dist_eq,abs_le];constructor <;>linarith only [V.1,V.2,R0]
        have Q0:b x.1=1:=b.one_of_mem_closedBall E
        unfold J0 K0;rw [Q0,one_mul,one_mul]
      · obtain ⟨R0,A0⟩:=compact_chart_derivatives_outside SZ (φ:=x.2) V
        rw [compact_chart_radial_eq Cψ] at R0
        rw [compact_chart_angular_eq Cψ] at A0
        change compactChartPartialR ψ x=0 at R0
        change compactChartPartialA ψ x=0 at A0
        rw [R0,A0]
        ring
  have Y:(∫x,F x*ψ x ∂diskMeasure)=∫x,F0 x*ψ x ∂diskMeasure:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change F x*ψ x=F0 x*ψ x
      by_cases V:x.1∈Icc (t-r) (t+r)
      · have E:dist x.1 t≤2*r:=by
          rw [Real.dist_eq,abs_le];constructor <;>linarith only [V.1,V.2,R0]
        have Q0:b x.1=1:=b.one_of_mem_closedBall E
        unfold F0;rw [Q0,one_mul]
      · rw [SZ x V,mul_zero,mul_zero]
  rw [X,Y,actual_regular_momentum_divergence_green (J3.of_le (by decide)) (K3.of_le (by decide))
    (Cψ.of_le (by decide)) P2 Pψ (fun η=>SZ (0,η) (fun V=>not_le_of_gt L V.1))
    (fun η=>SZ (1,η) (fun V=>not_le_of_gt B V.2))] at W0
  have I1:Integrable (fun x=>regularChartMomentumDivergence J0 K0 x*ψ x) diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp ((regular_chart_momentum_div_contDiff J3 K3).continuous.mul Cψ.continuous)).integrable (by norm_num)
  have I2:Integrable (fun x=>F0 x*ψ x) diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp (F2.continuous.mul Cψ.continuous)).integrable (by norm_num)
  have Z:(∫x,f x*ψ x ∂diskMeasure)=0:=by
    have E:(fun x=>f x*ψ x)=(fun x=>F0 x*ψ x+regularChartMomentumDivergence J0 K0 x*ψ x):=by
      funext x;unfold f;ring
    rw [E,integral_add I2 I1]
    linarith only [W0]
  let v:=fun x=>c x.1*(f x)^2
  have VC:Continuous v:=((show ContDiff ℝ 1 c from c.contDiff).continuous.comp continuous_fst).mul (f2.continuous.pow 2)
  have VI:= (actual_prescribed_continuous_source_disk_memLp VC).integrable (by norm_num)
  have VZ:(∫x,v x ∂diskMeasure)=0:=by
    apply Eq.trans _ Z;apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold v ψ;ring
  have VN:0≤ᵐ[diskMeasure] v:=ae_of_all _ fun _=>mul_nonneg c.nonneg (sq_nonneg _)
  have Z0:v=ᵐ[diskMeasure] 0:=(integral_eq_zero_iff_of_nonneg_ae VN VI).mp VZ
  have E:=actual_continuous_disk_ae_zero_interior VC Z0 (x:=(t,φ)) T Q
  change c t*(f (t,φ))^2=0 at E
  rw [c.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0≤r/2;positivity)),one_mul] at E
  have f0:f (t,φ)=0:=sq_eq_zero_iff.mp E
  have B1:b t=1:=b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0≤2*r;positivity))
  have JE:(fun s=>J0 (s,φ))=ᶠ[𝓝 t] (fun s=>J (s,φ)):=by
    filter_upwards [Metric.ball_mem_nhds t (show 0<r from R0)] with s H0
    have Q0:dist s t≤2*r:=le_trans (Metric.mem_ball.mp H0).le (by linarith only [R0])
    unfold J0;rw [b.one_of_mem_closedBall Q0,one_mul]
  have KE:(fun η=>K0 (t,η))=fun η=>K (t,η):=by funext η;unfold K0;rw [B1,one_mul]
  have FE:F0 (t,φ)=F (t,φ):=by unfold F0;rw [B1,one_mul]
  unfold f regularChartMomentumDivergence at f0
  rw [FE,←actual_chart_radial_partial_of_c1 (J3.of_le (by decide)),
    ←actual_chart_angular_partial_of_c1 (K3.of_le (by decide)),JE.deriv_eq,KE] at f0
  linarith only [f0]

#print axioms actual_covariant_local_distribution_strong
end AdS4CFT3.DiskQES.Covariant
