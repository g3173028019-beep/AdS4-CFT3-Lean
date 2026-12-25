import AdS4CFT3.DiskQESAngularPositiveModeParsevalDensity
import AdS4CFT3.DiskQESAngularStateModeUVFlux
import AdS4CFT3.DiskQESAngularStateModePositiveAxisFlux
import AdS4CFT3.DiskQESAngularModeResolventEstimate

/-!
# Full actual mode energy balance and extra angular L²-state smoothing
The true state source mode has finite weighted energy and
UV normalizable flux, and its positive-mode axis energy
flux vanishes from actual finite energy. The genuine compact
AC energy balance then gives
 E_q=∫₀¹ F_q v_q .
The exact physical w≥4 coercivity and Young's inequality
derive q² E_q ≤ (1/4)∫₀¹ F_q². Thus plain measured L²
state height forces already supply a full extra angular
energy derivative in their nonzero-frequency response,
rather than needing a state derivative regularity input.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_interval_integrable_compact_exhaustion {f : ℝ→ℝ} (I : IntervalIntegrable f volume 0 1):
    Tendsto (fun δ:ℝ=>∫t in δ..(1-δ),f t) (𝓝[>] (0:ℝ)) (𝓝 (∫t in Ioo (0:ℝ) 1,f t)) := by
  let g:=fun t=>∫x in (0:ℝ)..t,f x
  have C:ContinuousOn g (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I (a:=(0:ℝ)) left_mem_uIcc
  have L0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L:=C 0 ⟨le_rfl,zero_le_one⟩
    have N:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0:=nhdsWithin_le_of_mem (mem_of_superset
      (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    simpa [g] using L.mono_left N
  have L1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (∫t in Ioo (0:ℝ) 1,f t)):=by
    have L:=C 1 ⟨zero_le_one,le_rfl⟩
    have N:𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1:=nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    exact L.mono_left N
  have A:=((L1.comp actual_reflect_axis_from_rim).sub L0)
  rw [sub_zero] at A
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with δ D
  have P:δ≤1-δ:=by linarith only [D.2]
  have I0:IntervalIntegrable f volume 0 δ:=I.mono_set (by
    rw [uIcc_of_le D.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right (by linarith only [D.2]))
  have I1:IntervalIntegrable f volume δ (1-δ):=I.mono_set (by
    rw [uIcc_of_le P,uIcc_of_le zero_le_one];exact Icc_subset_Icc D.1.le (by linarith only [D.1]))
  have E:=intervalIntegral.integral_add_adjacent_intervals I0 I1
  change g (1-δ)-g δ=_
  change g δ+(∫t in δ..(1-δ),f t)=g (1-δ) at E
  linarith only [E]

theorem actual_state_modal_full_energy_identity {q : ℕ} {F f g v : ℝ→ℝ} (V : GlobalStatePhysicalMode q F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) (V0 : MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (L0 : Tendsto (stateModalEnergyFlux v) (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto (stateModalEnergyFlux v) (𝓝[<] (1:ℝ)) (𝓝 0)):
    (∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t)=∫t in Ioo (0:ℝ) 1,F t*v t := by
  have I:=actual_state_modal_energy_density_integrable R A F0 V0
  have I0:IntervalIntegrable (stateModalEnergyDensity q F v) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr I
  have L:=actual_interval_integrable_compact_exhaustion I0
  have FI:IntegrableOn F (Ioo (0:ℝ) 1) volume:=F0.integrable (by norm_num)
  have B:=((L1.comp actual_reflect_axis_from_rim).sub L0)
  rw [sub_self] at B
  have L2:Tendsto (fun δ:ℝ=>∫t in δ..(1-δ),stateModalEnergyDensity q F v t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply B.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with δ D
    have P:δ≤1-δ:=by linarith only [D.2]
    have S:1-δ<1:=by linarith only [D.1]
    have I1:IntervalIntegrable F volume δ (1-δ):=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le P).mpr (FI.mono_set (fun t T=>⟨D.1.trans T.1,T.2.trans_lt S⟩))
    exact (actual_state_modal_compact_energy_balance V D.1 P S I1).symm
  have E:=tendsto_nhds_unique L L2
  change (∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t-F t*v t)=0 at E
  have I2:IntegrableOn (physicalClassicalModeDensity q v) (Ioo (0:ℝ) 1) volume:=R.add A
  have I3:IntegrableOn (fun t=>F t*v t) (Ioo (0:ℝ) 1) volume:=F0.integrable_mul V0
  rw [integral_sub I2 I3] at E
  exact sub_eq_zero.mp E

theorem actual_state_positive_modal_energy_smoothing {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) (V0 : MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (E : (∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t)=∫t in Ioo (0:ℝ) 1,F t*v t):
    (q:ℝ)^2*(∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t)≤(1/4)*(∫t in Ioo (0:ℝ) 1,(F t)^2) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have Q0:0<(q:ℝ)^2:=sq_pos_of_pos (Nat.cast_pos.mpr Q)
  have B:(4*(q:ℝ)^2)*(∫t,v t^2 ∂μ)≤∫t,physicalClassicalModeDensity q v t ∂μ:=by
    rw [←integral_const_mul]
    apply integral_mono_ae (V0.integrable_sq.const_mul _) (R.add A)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have L:=mode_energy_pointwise_coercive q v T
    change _≤physicalClassicalModeDensity q v t
    unfold physicalClassicalModeDensity modeWeakPair at *
    nlinarith only [L]
  have Y:(∫t,F t*v t ∂μ)≤(∫t,(F t)^2 ∂μ)/(8*(q:ℝ)^2)+2*(q:ℝ)^2*(∫t,v t^2 ∂μ):=by
    rw [←integral_div,←integral_const_mul,←integral_add (F0.integrable_sq.div_const _) (V0.integrable_sq.const_mul _)]
    apply integral_mono_ae (F0.integrable_mul V0) ((F0.integrable_sq.div_const _).add (V0.integrable_sq.const_mul _))
    exact ae_of_all _ fun t=>by
      change F t*v t≤F t^2/(8*(q:ℝ)^2)+2*(q:ℝ)^2*v t^2
      simpa only [neg_mul,neg_sq,neg_neg] using mode_young_source_bound Q (-F t) (v t)
  have L:(∫t,physicalClassicalModeDensity q v t ∂μ)≤(∫t,(F t)^2 ∂μ)/(4*(q:ℝ)^2):=by
    change (∫t,physicalClassicalModeDensity q v t ∂μ)=∫t,F t*v t ∂μ at E
    have T0:(∫t,(F t)^2 ∂μ)/(4*(q:ℝ)^2)=2*((∫t,(F t)^2 ∂μ)/(8*(q:ℝ)^2)):=by ring
    rw [T0]
    linarith only [Y,B,E]
  have K0:=mul_le_mul_of_nonneg_left L Q0.le
  have Z:(q:ℝ)^2*((∫t,(F t)^2 ∂μ)/(4*(q:ℝ)^2))=(1/4)*(∫t,(F t)^2 ∂μ):=by
    field_simp [Q0.ne'] <;> ring
  rw [Z] at K0
  exact K0

#print axioms actual_state_positive_modal_energy_smoothing
end AdS4CFT3.DiskQES.Angular
