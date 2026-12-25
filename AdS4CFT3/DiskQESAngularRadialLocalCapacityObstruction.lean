import AdS4CFT3.DiskQESAngularRadialCompactDerivativeTrial
import AdS4CFT3.DiskQESAngularAttainedDualSegmentDerivative

/-!
# Actual local radial flux capacity obstructs every full periodic dual certificate

A genuinely overcritical radial tail on an interior
strip can be probed by a smooth compactly supported
radial derivative, while the physical test height
is free to remain constant at the axis. Its true
weighted gradient has the chosen sign. The natural
balanced current would then perform strictly more
work than any admissible current on the positive
measure bump plateau. Yet both currents have
identical full physical state work. Contradiction.
This necessity uses no angular symmetry assumption
on the competing feasible measured current.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem signed_admissible_radial_component_capacity {t r a σ : ℝ}
    (T : 0<t) (S : σ^2=1) (J : t^2*(r^2+a^2)≤1):
    σ*r≤1/t := by
  have A:(σ*r*t)^2≤1:=by
    have W:t^2*r^2≤t^2*(r^2+a^2):=by nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg a)]
    calc
      _=t^2*r^2:=by rw [mul_pow,mul_pow,S,one_mul];ring
      _≤1:=W.trans J
  apply (le_div_iff₀ T).mpr
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs,one_pow]))

theorem actual_radial_local_capacity_no_dual_of_radial_work_match {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (Gforce : DiskGradientL2)
    (Match : ∀q : ℝ→ℝ,∀V:PhysicalFiniteGraph (radialCompactDerivativeGraph q),
      let v:periodicPhysicalClosure H P:=⟨diskEnergyVector V,periodic_gradient_mem H P V (radial_compact_derivative_graph_periodic q)⟩
      inner ℝ Gforce (periodicHeightOperator H P v)=inner ℝ (generalRadialDiskForce S) (periodicHeightOperator H P v))
    (eps : ℝ)
    {a r σ : ℝ} (R : 0<r) (A : 0<a-r) (B : a+r<1) (Sign : σ^2=1)
    (Q : ∀t∈Ioo (a-r) (a+r),sqrt (radialWeight t)<σ*t*radialAffineStateCurrent eps F t):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P Gforce eps k := by
  rintro ⟨k,K⟩
  let b:ContDiffBump a:=⟨r/2,r,by linarith only [R],by linarith only [R]⟩
  let q:=fun t:ℝ=>σ*b t
  have Sign0:|σ|=1:=by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs,one_pow] using Sign
  have Q0:ContDiff ℝ 1 q:=contDiff_const.mul b.contDiff
  have Q1:∀t,|q t|≤1:=by
    intro t
    unfold q
    rw [abs_mul,Sign0,one_mul,abs_of_nonneg b.nonneg]
    exact b.le_one
  have Q2:∀t≤a-r,q t=0:=by
    intro t T
    have C:b.rOut≤dist t a:=by
      change r≤dist t a
      rw [Real.dist_eq]
      exact (show r≤ -(t-a) by linarith only [T]).trans (neg_le_abs _)
    unfold q
    rw [b.zero_of_le_dist C,mul_zero]
  let V:=radial_compact_derivative_graph_physical Q0 A zero_le_one Q1 Q2
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector V,periodic_gradient_mem H P V (radial_compact_derivative_graph_periodic q)⟩
  let j:=generalRadialNaturalCurrent S eps
  let f:=physicalDualSegmentWork k j v.1
  have J0:=general_radial_current_actual_balance H P S eps v
  have K0:=K.2 v
  have E:inner ℝ Gforce (periodicHeightOperator H P v)=inner ℝ (generalRadialDiskForce S) (periodicHeightOperator H P v):=Match q V
  rw [E] at K0
  have I:Integrable f diskMeasure:=physical_dual_segment_work_integrable k j v.1
  have Z:(∫x,f x ∂diskMeasure)=0:=by
    unfold f
    rw [physical_dual_segment_work_integral,inner_sub_left]
    change inner ℝ j v.1-inner ℝ k v.1=0
    linarith only [J0,K0]
  have R0:((v.1 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>sqrt (radialWeight x.1)*q x.1):=by
    change ((diskEnergyVector V) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
    apply ((physical_weighted_R_memLp V).coeFn_toLp).trans
    exact ae_of_all _ fun x=>by unfold physicalWeightedR measuredGraphR;rw [radial_compact_derivative_graph_radial Q0.continuous]
  have A0:((v.1 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun _=>0):=by
    change ((diskEnergyVector V) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
    apply ((physical_weighted_A_memLp V).coeFn_toLp).trans
    exact ae_of_all _ fun x=>by unfold physicalWeightedA measuredGraphA;rw [radial_compact_derivative_graph_angular,mul_zero]
  have C:∀ᵐx ∂diskMeasure,0≤f x ∧ (0<b x.1→0<f x):=by
    filter_upwards [R0,A0,(general_radial_natural_current_representatives S eps).1,K.1,ae_actual_depth] with x RV AV JJ KK X
    have W:0<sqrt (radialWeight x.1):=sqrt_pos.mpr (div_pos (ang_pos X) (sq_pos_of_pos X.1))
    have U:σ*k 0 x≤1/x.1:=signed_admissible_radial_component_capacity X.1 Sign KK
    have E:f x=(σ*(radialAffineStateCurrent eps F x.1/sqrt (radialWeight x.1))-σ*k 0 x)*
          (sqrt (radialWeight x.1)*b x.1):=by
      unfold f physicalDualSegmentWork
      change ((j 0 x-k 0 x)*v.1 0 x+(j 1 x-k 1 x)*v.1 1 x)=_
      rw [RV,AV,JJ]
      unfold q
      ring
    rw [E]
    by_cases B0:b x.1=0
    · rw [B0,mul_zero,mul_zero]
      exact ⟨le_rfl,fun H0=>(lt_irrefl _ H0).elim⟩
    have P0:0<b x.1:=lt_of_le_of_ne b.nonneg (Ne.symm B0)
    have T:x.1∈Ioo (a-r) (a+r):=by
      have Y:dist x.1 a<r:=by
        by_contra! N
        exact B0 (b.zero_of_le_dist N)
      rw [Real.dist_eq] at Y
      exact ⟨by linarith only [(abs_lt.mp Y).1],by linarith only [(abs_lt.mp Y).2]⟩
    have G:=Q x.1 T
    have J1:1/x.1<σ*(radialAffineStateCurrent eps F x.1/sqrt (radialWeight x.1)):=by
      rw [←mul_div_assoc]
      apply (div_lt_div_iff₀ X.1 W).mpr
      simpa only [one_mul,mul_assoc,mul_comm,mul_left_comm] using G
    have P1:0<(σ*(radialAffineStateCurrent eps F x.1/sqrt (radialWeight x.1))-σ*k 0 x)*
          (sqrt (radialWeight x.1)*b x.1):=mul_pos (sub_pos.mpr (U.trans_lt J1)) (mul_pos W P0)
    exact ⟨P1.le,fun _=>P1⟩
  have E0:f=ᵐ[diskMeasure] 0:=(integral_eq_zero_iff_of_nonneg_ae (C.mono fun _ X=>X.1) I).mp Z
  have E1:∀ᵐx ∂diskMeasure,b x.1=0:=by
    filter_upwards [E0,C] with x E X
    by_contra! N
    have L:0<b x.1:=lt_of_le_of_ne b.nonneg (Ne.symm N)
    have W:=X.2 L
    change f x=0 at E
    exact (lt_irrefl _ (E ▸ W))
  have V0:Ioo (a-r/2) (a+r/2)×ˢ Ioc (0:ℝ) (2*π)⊆{x:ℝ×ℝ | ¬b x.1=0}:=by
    intro x X
    have L:dist x.1 a≤b.rIn:=by
      change dist x.1 a≤r/2
      rw [Real.dist_eq]
      apply abs_le.mpr
      exact ⟨by linarith only [X.1.1],by linarith only [X.1.2]⟩
    change b x.1≠0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr L)]
    exact one_ne_zero
  have Y:=measure_mono_null V0 (ae_iff.mp E1)
  change (RadialChartMeasure.prod fullCircleVolume) _=0 at Y
  rw [Measure.prod_prod] at Y
  have S0:Ioo (a-r/2) (a+r/2)⊆Ioo (0:ℝ) 1:=fun t T=>
    ⟨by linarith only [T.1,A,R],by linarith only [T.2,B,R]⟩
  have R1:RadialChartMeasure (Ioo (a-r/2) (a+r/2))=ENNReal.ofReal r:=by
    unfold RadialChartMeasure
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left S0,Real.volume_Ioo]
    ring_nf
  have A1:fullCircleVolume (Ioc (0:ℝ) (2*π))=ENNReal.ofReal (2*π):=by
    unfold fullCircleVolume
    rw [Measure.restrict_apply measurableSet_Ioc,inter_self,Real.volume_Ioc,sub_zero]
  rw [R1,A1] at Y
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr R).ne' (ENNReal.ofReal_pos.mpr (by positivity : 0<2*π)).ne') Y

theorem actual_radial_local_capacity_no_dual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    {a r σ : ℝ} (R : 0<r) (A : 0<a-r) (B : a+r<1) (Sign : σ^2=1)
    (Q : ∀t∈Ioo (a-r) (a+r),sqrt (radialWeight t)<σ*t*radialAffineStateCurrent eps F t):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k :=
  actual_radial_local_capacity_no_dual_of_radial_work_match H P S (generalRadialDiskForce S)
    (fun _ _=>rfl) eps R A B Sign Q

#print axioms actual_radial_local_capacity_no_dual
end AdS4CFT3.DiskQES.Angular
