import AdS4CFT3.DiskQESAngularRegularStrongEulerGreen

/-! # True localized strong Euler residual of a regular prescribed-state QES

Localize the exact physical momenta by a radial cutoff equal to one on
the support of a smaller radial test. The localized divergence is
genuinely C², and the square-residual test is an actual compact,
periodic, finite-energy graph. The original full weak dual balance and
actual Green formula force its nonnegative squared residual integral
to vanish. Positive-measure interior neighborhoods then force the
pointwise strong Euler equation. This is conditional on supplied
regular slopes and regular prescribed state input, not an elliptic
regularity theorem for arbitrary quantum entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_regular_inverse_strong_euler_local_test {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 F) (PF : CirclePeriodicGraph (compactChartGraph F))
    (eps : ℝ) {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (J : PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C.continuous) eps (exactWeakAreaForceVector u))
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (Q : φ∈Ioo (0:ℝ) (2*π)):
    deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
      deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ) := by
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
  let J0:=fun x=>b x.1*regularInverseRadialMomentum R A x
  let K0:=fun x=>b x.1*regularInverseAngularMomentum R A x
  have CJ:ContDiff ℝ 3 J0:=regular_inverse_momentum_collar_contDiff
    (fun _ X=>(regular_inverse_momenta_contDiffAt CR CA X).1) b.contDiff BL BR BZ
  have CK:ContDiff ℝ 3 K0:=regular_inverse_momentum_collar_contDiff
    (fun _ X=>(regular_inverse_momenta_contDiffAt CR CA X).2) b.contDiff BL BR BZ
  obtain ⟨PJ,PK⟩:=regular_inverse_momenta_periodic S.radialPeriodic S.angularPeriodic
  have P1:CirclePeriodicGraph (compactChartGraph J0):=by
    intro s η;change b s*regularInverseRadialMomentum R A (s,η+2*π)=b s*regularInverseRadialMomentum R A (s,η)
    rw [show regularInverseRadialMomentum R A (s,η+2*π)=regularInverseRadialMomentum R A (s,η) from PJ s η]
  have P2:CirclePeriodicGraph (compactChartGraph K0):=by
    intro s η;change b s*regularInverseAngularMomentum R A (s,η+2*π)=b s*regularInverseAngularMomentum R A (s,η)
    rw [show regularInverseAngularMomentum R A (s,η+2*π)=regularInverseAngularMomentum R A (s,η) from PK s η]
  let f:=fun x=>eps*F x-regularChartMomentumDivergence J0 K0 x
  have CF:ContDiff ℝ 2 f:=(contDiff_const.mul C).sub (regular_chart_momentum_div_contDiff CJ CK)
  have PDF:=regular_chart_momentum_div_periodic CJ CK P1 P2
  have PF0:CirclePeriodicGraph (compactChartGraph f):=by
    intro s η
    change eps*F (s,η+2*π)-regularChartMomentumDivergence J0 K0 (s,η+2*π)=
      eps*F (s,η)-regularChartMomentumDivergence J0 K0 (s,η)
    rw [show F (s,η+2*π)=F (s,η) from PF s η,
      show regularChartMomentumDivergence J0 K0 (s,η+2*π)=regularChartMomentumDivergence J0 K0 (s,η) from PDF s η]
  let ψ:=fun x=>c x.1*f x
  have Cψ:ContDiff ℝ 2 ψ:=(c.contDiff.comp contDiff_fst).mul CF
  have Pψ:CirclePeriodicGraph (compactChartGraph ψ):=by
    intro s η
    change c s*f (s,η+2*π)=c s*f (s,η)
    rw [show f (s,η+2*π)=f (s,η) from PF0 s η]
  have SZ:∀x:ℝ×ℝ,x.1∉Icc (t-r) (t+r)→ψ x=0:=by
    intro x U
    have V:r≤dist x.1 t:=by
      rw [Real.dist_eq]
      by_contra! B
      exact U ⟨by linarith only [(abs_lt.mp B).1],by linarith only [(abs_lt.mp B).2]⟩
    unfold ψ;rw [c.zero_of_le_dist V,zero_mul]
  have L:0<t-r:=by linarith only [R0,R1]
  have B:t+r<1:=by linarith only [R0,R2]
  let G:=compact_chart_trial_physical Cψ Pψ L B SZ
  have W:=actual_regular_inverse_momentum_weak_balance H P C.continuous eps S J G Pψ
  have X:(∫x,regularInverseRadialMomentum R A x*measuredGraphR (compactChartGraph ψ) x+
        regularInverseAngularMomentum R A x*measuredGraphA (compactChartGraph ψ) x ∂diskMeasure)=
      ∫x,J0 x*compactChartPartialR ψ x+K0 x*compactChartPartialA ψ x ∂diskMeasure:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change regularInverseRadialMomentum R A x*graphRadial (compactChartGraph ψ) x.1 x.2+
        regularInverseAngularMomentum R A x*graphAngular (compactChartGraph ψ) x.1 x.2=
        J0 x*compactChartPartialR ψ x+K0 x*compactChartPartialA ψ x
      rw [compact_chart_radial_eq Cψ,compact_chart_angular_eq Cψ]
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
  rw [X,actual_regular_momentum_divergence_green (CJ.of_le (by decide)) (CK.of_le (by decide))
    (Cψ.of_le (by decide)) P2 Pψ (fun η=>SZ (0,η) (fun V=>not_le_of_gt L V.1))
    (fun η=>SZ (1,η) (fun V=>not_le_of_gt B V.2))] at W
  have I1:Integrable (fun x=>regularChartMomentumDivergence J0 K0 x*ψ x) diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp ((regular_chart_momentum_div_contDiff CJ CK).continuous.mul Cψ.continuous)).integrable (by norm_num)
  have I2:Integrable (fun x=>eps*F x*ψ x) diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp ((continuous_const.mul C.continuous).mul Cψ.continuous)).integrable (by norm_num)
  change -(∫x,regularChartMomentumDivergence J0 K0 x*ψ x ∂diskMeasure)+
    (∫x,eps*F x*ψ x ∂diskMeasure)=0 at W
  have Z:(∫x,f x*ψ x ∂diskMeasure)=0:=by
    have E:(fun x=>f x*ψ x)=(fun x=>eps*F x*ψ x-regularChartMomentumDivergence J0 K0 x*ψ x):=by
      funext x;unfold f;ring
    rw [E,integral_sub I2 I1]
    linarith only [W]
  let v:=fun x=>c x.1*(f x)^2
  have VC:Continuous v:=((show ContDiff ℝ 1 c from c.contDiff).continuous.comp continuous_fst).mul (CF.continuous.pow 2)
  have VI:Integrable v diskMeasure:=(actual_prescribed_continuous_source_disk_memLp VC).integrable (by norm_num)
  have VZ:(∫x,v x ∂diskMeasure)=0:=by
    apply Eq.trans _ Z;apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold v ψ;ring
  have VN:0≤ᵐ[diskMeasure] v:=ae_of_all _ fun _=>mul_nonneg c.nonneg (sq_nonneg _)
  have Z0:v=ᵐ[diskMeasure] 0:=(integral_eq_zero_iff_of_nonneg_ae VN VI).mp VZ
  have E:=actual_continuous_disk_ae_zero_interior VC Z0 (x:=(t,φ)) T Q
  change c t*(f (t,φ))^2=0 at E
  rw [c.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0≤r/2;positivity)),one_mul] at E
  have F0:f (t,φ)=0:=sq_eq_zero_iff.mp E
  have B1:b t=1:=b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0≤2*r;positivity))
  have JE:(fun s=>J0 (s,φ))=ᶠ[𝓝 t] (fun s=>regularInverseRadialMomentum R A (s,φ)):=by
    filter_upwards [Metric.ball_mem_nhds t (show 0<r from R0)] with s H0
    have Q0:dist s t≤2*r:=le_trans (Metric.mem_ball.mp H0).le (by linarith only [R0])
    unfold J0;rw [b.one_of_mem_closedBall Q0,one_mul]
  have KE:(fun η=>K0 (t,η))=fun η=>regularInverseAngularMomentum R A (t,η):=by
    funext η;unfold K0;rw [B1,one_mul]
  unfold f regularChartMomentumDivergence at F0
  rw [←actual_chart_radial_partial_of_c1 (CJ.of_le (by decide)),
    ←actual_chart_angular_partial_of_c1 (CK.of_le (by decide)),JE.deriv_eq,KE] at F0
  linarith only [F0]

#print axioms actual_regular_inverse_strong_euler_local_test
end AdS4CFT3.DiskQES.Angular
