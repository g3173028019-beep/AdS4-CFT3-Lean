import AdS4CFT3.ThermalHairPolarJointCompactSlabProfiles
import AdS4CFT3.ThermalHairPolarJointUniformBoundaryNormal
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Joint continuity of the true boundary-normalized optical phase

The physical stationary Cauchy data require exp(z τ),
where τ is the actual exterior optical primitive with UV
value zero, not a freely chosen one-parameter phase. In
moving-distance coordinates the reciprocal speed is
jointly continuous at every positive distance and has a
common integrable tail. Finite interval integration and
the genuine UV normalization thus imply joint τ at any
fixed positive moving-distance matching radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set MeasureTheory Complex UniformBoundary
open scoped Topology Interval

variable {X:Type*} [TopologicalSpace X] {x0:X}

theorem joint_compact_interval_integral_continuity {a b:ℝ} (ab:a≤b)
    (f:X→ℝ→ℝ) (Cont:∀x,ContinuousOn (f x) (Icc a b))
    (J:∀t∈Icc a b,ContinuousAt (fun w:X×ℝ=>f w.1 w.2) (x0,t)):
    ContinuousAt (fun x=>∫t in a..b,f x t) x0:=by
  let P:X→C(Icc a b,ℝ):=fun x=>⟨fun t:Icc a b=>f x t.val,continuousOn_iff_continuous_restrict.mp (Cont x)⟩
  have PC:ContinuousAt (P:X→C(Icc a b,ℝ)) x0:=by
    apply joint_compact_profile_norm_continuity P
    intro t
    have L:ContinuousAt (fun w:X×Icc a b=>(w.1,w.2.val)) (x0,t):=
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt
    exact (J t.val t.property).tendsto.comp L.tendsto
  have N:Tendsto (fun x=>‖P x-P x0‖) (𝓝 x0) (𝓝 0):=by simpa using (PC.sub (continuousAt_const (y:=P x0))).norm.tendsto
  change Tendsto (fun x=>∫t in a..b,f x t) (𝓝 x0) (𝓝 (∫t in a..b,f x0 t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (by simpa using N.const_mul (b-a))
  apply Eventually.of_forall
  intro x
  have U:(∫t in a..b,f x t)-(∫t in a..b,f x0 t)=∫t in a..b,f x t-f x0 t:=by
    exact (intervalIntegral.integral_sub ((Cont x).intervalIntegrable_of_Icc ab) ((Cont x0).intervalIntegrable_of_Icc ab)).symm
  rw [U]
  have B(t:ℝ)(ht:t∈uIoc a b):‖f x t-f x0 t‖≤‖P x-P x0‖:=by
    rw [uIoc_of_le ab] at ht
    exact (P x-P x0).norm_coe_le_norm ⟨t,Ioc_subset_Icc_self ht⟩
  exact (intervalIntegral.norm_integral_le_of_norm_le_const B).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr ab),mul_comm])

theorem actual_joint_normalized_optical_clock {a c:ℝ} (ac:a≤c) (s τ:X→ℝ→ℝ) (cap:ℝ→ℝ)
    (pos:∀x,∀t≥a,0<s x t) (cont:∀x,ContinuousOn (s x) (Ici a))
    (J:∀t≥a,ContinuousAt (fun w:X×ℝ=>s w.1 w.2) (x0,t))
    (I:IntegrableOn cap (Ioi c))
    (D:∀ᶠ x in 𝓝 x0,∀t≥a,HasDerivAt (τ x) (1/s x t) t)
    (UV:∀ᶠ x in 𝓝 x0,Tendsto (τ x) atTop (𝓝 0))
    (B:∀ᶠ x in 𝓝 x0,∀t≥c,|1/s x t|≤cap t):
    ContinuousAt (fun x=>τ x a) x0:=by
  have F(t:ℝ)(ht:a≤t):ContinuousAt (fun x=>∫r in a..t,1/s x r) x0:=by
    apply joint_compact_interval_integral_continuity ht
    · intro x
      exact (continuousOn_const.div ((cont x).mono (Icc_subset_Ici_self)) (fun r hr=>(pos x r hr.1).ne'))
    · intro r hr
      exact continuousAt_const.div (J r hr.1) (pos x0 r hr.1).ne'
  have Normal:∀ᶠ x in 𝓝 x0,(∀t≥c,HasDerivAt (fun t=>(τ x t:ℂ)) (1/(s x t:ℂ)) t)∧
      (∀t≥c,‖1/(s x t:ℂ)‖≤cap t):=by
    filter_upwards [D,B] with x dx bx
    refine ⟨fun t ht=>by simpa using (dx t (ac.trans ht)).ofReal_comp,?_⟩
    intro t ht
    simpa only [←Complex.ofReal_div,←Complex.ofReal_one,Complex.norm_real,Real.norm_eq_abs] using bx t ht
  have Tail:Tendsto (fun t:ℝ=>∫r in Ioi t,cap r) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  have error:∀ᶠ x in 𝓝 x0,∀t≥c,|τ x t|≤∫r in Ioi t,cap r:=by
    filter_upwards [Normal,UV] with x N L
    have L0:Tendsto (fun t=>(τ x t:ℂ)) atTop (𝓝 0):=by
      change Tendsto (Complex.ofReal ∘ τ x) atTop (𝓝 0)
      simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp L
    intro t ht
    have H:=joint_terminal_error_of_common_normal (x:=x) (f:=fun x t=>(τ x t:ℂ)) (j:=fun x t=>1/(s x t:ℂ)) N.1 N.2 I ht
    have e:jointTerminal (fun x t=>(τ x t:ℂ)) x=0:=tendsto_nhds_unique H.1 L0
    simpa [e,Complex.norm_real,Real.norm_eq_abs] using H.2
  have finite:∀ᶠ x in 𝓝 x0,∀t≥a,τ x t-τ x a=∫r in a..t,1/s x r:=by
    filter_upwards [D] with x dx
    intro t ht
    have h:ContinuousOn (τ x) (Icc a t):=fun r hr=>(dx r hr.1).continuousAt.continuousWithinAt
    have j:ContinuousOn (fun r=>1/s x r) (Icc a t):=continuousOn_const.div ((cont x).mono Icc_subset_Ici_self) (fun r hr=>(pos x r hr.1).ne')
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h (fun r hr=>dx r hr.1.le) (j.intervalIntegrable_of_Icc ht)).symm
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have e3:0<ε/3:=by positivity
  obtain ⟨b,hb⟩:=eventually_atTop.mp (Tail.eventually (Iio_mem_nhds e3))
  let t:=max c b
  have ct:c≤t:=le_max_left _ _
  have at0:a≤t:=ac.trans ct
  have bt:b≤t:=le_max_right _ _
  have W:=hb t bt
  have J0:=Metric.tendsto_nhds.mp (F t at0).tendsto (ε/3) e3
  have E0:=error.self_of_nhds t ct
  have Q0:=finite.self_of_nhds t at0
  filter_upwards [error,finite,J0] with x E Q near
  rw [Real.dist_eq] at near ⊢
  have E1:=E t ct
  have Q1:=Q t at0
  calc
    |τ x a-τ x0 a|=|τ x t-τ x0 t-((∫r in a..t,1/s x r)-(∫r in a..t,1/s x0 r))|:=by rw [←Q1,←Q0];ring_nf
    _≤|τ x t-τ x0 t|+|(∫r in a..t,1/s x r)-(∫r in a..t,1/s x0 r)|:=abs_sub _ _
    _≤|τ x t|+|τ x0 t|+|(∫r in a..t,1/s x r)-(∫r in a..t,1/s x0 r)|:=add_le_add (abs_sub _ _) le_rfl
    _<ε:=by linarith

#print axioms actual_joint_normalized_optical_clock
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
