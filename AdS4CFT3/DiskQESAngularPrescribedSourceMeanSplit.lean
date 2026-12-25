import AdS4CFT3.DiskQESAngularIndependentMeanZeroStateDualEndpoint

/-!
# Actual circular mean and nonuniform part of an independently given physical source
Every supplied continuous periodic compact-interior
state force splits into its literal circular average
and the residual of zero circular mean. Both are
continuous, inherit radial support, and the residual
is genuinely periodic. On the physical chart a
uniform source magnitude M bounds the mean by M
and mean-zero part by 2M. These are actual finite
integrals, not a formal Fourier truncation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def prescribedCircularMean (F : ℝ×ℝ→ℝ) (t : ℝ):ℝ:=
  (∫φ in (0:ℝ)..2*π,F (t,φ))/(2*π)

def prescribedMeanZeroRemainder (F : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=F x-prescribedCircularMean F x.1

theorem actual_prescribed_circular_mean_continuous {F : ℝ×ℝ→ℝ} (C : Continuous F):
    Continuous (prescribedCircularMean F) := by
  have A: Continuous (fun t:ℝ=>∫φ in Icc (0:ℝ) (2*π),F (t,φ)):=
    continuous_parametric_integral_of_continuous (f:=fun t:ℝ=>fun φ:ℝ=>F (t,φ)) C isCompact_Icc
  have E:prescribedCircularMean F=fun t=>(∫φ in Icc (0:ℝ) (2*π),F (t,φ))/(2*π):=by
    funext t
    unfold prescribedCircularMean
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  rw [E]
  exact A.div_const _

theorem actual_prescribed_mean_zero_remainder_continuous {F : ℝ×ℝ→ℝ} (C : Continuous F):
    Continuous (prescribedMeanZeroRemainder F):=C.sub ((actual_prescribed_circular_mean_continuous C).comp continuous_fst)

theorem actual_prescribed_mean_zero_remainder_periodic {F : ℝ×ℝ→ℝ}
    (P : CirclePeriodicGraph (compactChartGraph F)):
    CirclePeriodicGraph (compactChartGraph (prescribedMeanZeroRemainder F)) := by
  intro t φ
  change F (t,φ+2*π)-prescribedCircularMean F t=F (t,φ)-prescribedCircularMean F t
  rw [show F (t,φ+2*π)=F (t,φ) from P t φ]

theorem actual_prescribed_mean_zero_remainder_integral {F : ℝ×ℝ→ℝ} (C : Continuous F) (t : ℝ):
    (∫φ in (0:ℝ)..2*π,prescribedMeanZeroRemainder F (t,φ))=0 := by
  have A:Continuous (fun φ:ℝ=>F (t,φ)):=C.comp (continuous_const.prodMk continuous_id)
  change (∫φ in (0:ℝ)..2*π,F (t,φ)-prescribedCircularMean F t)=0
  rw [intervalIntegral.integral_sub (A.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold prescribedCircularMean
  field_simp [(show 0<(2*π:ℝ) by positivity).ne'] <;> ring

theorem actual_prescribed_circular_mean_support {F : ℝ×ℝ→ℝ} {a b : ℝ}
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0) {t : ℝ} (T : t∉Icc a b):
    prescribedCircularMean F t=0 := by
  unfold prescribedCircularMean
  have E:(fun φ:ℝ=>F (t,φ))=fun _=>0:=funext fun φ=>S (t,φ) T
  rw [E,intervalIntegral.integral_zero,zero_div]

theorem actual_prescribed_remainder_support {F : ℝ×ℝ→ℝ} {a b : ℝ}
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0) {x : ℝ×ℝ} (T : x.1∉Icc a b):
    prescribedMeanZeroRemainder F x=0 := by
  unfold prescribedMeanZeroRemainder
  rw [S x T,actual_prescribed_circular_mean_support S T,sub_zero]

theorem actual_prescribed_circular_mean_bound {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M t : ℝ} (M0 : 0≤M) (U : ∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    |prescribedCircularMean F t|≤M := by
  have A:Continuous (fun φ:ℝ=>F (t,φ)):=C.comp (continuous_const.prodMk continuous_id)
  have B:|(∫φ in (0:ℝ)..2*π,F (t,φ))|≤(∫φ in (0:ℝ)..2*π,|F (t,φ)|):=
    intervalIntegral.abs_integral_le_integral_abs (by positivity)
  have D:(∫φ in (0:ℝ)..2*π,|F (t,φ)|)≤(∫_:ℝ in (0:ℝ)..2*π,M):=by
    apply intervalIntegral.integral_mono_on (by positivity) (A.abs.intervalIntegrable _ _) intervalIntegrable_const
    exact U
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at D
  unfold prescribedCircularMean
  rw [abs_div,abs_of_pos (show (0:ℝ)<2*π by positivity)]
  exact (div_le_iff₀ (show (0:ℝ)<2*π by positivity)).mpr ((B.trans D).trans_eq (by ring))

theorem actual_prescribed_mean_zero_remainder_bound {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M t φ : ℝ} (M0 : 0≤M) (U : ∀η∈Icc (0:ℝ) (2*π),|F (t,η)|≤M)
    (T : φ∈Icc (0:ℝ) (2*π)):
    |prescribedMeanZeroRemainder F (t,φ)|≤2*M:=by
  unfold prescribedMeanZeroRemainder
  exact (abs_sub _ _).trans ((add_le_add (U φ T) (actual_prescribed_circular_mean_bound C M0 U)).trans_eq (by ring))

#print axioms actual_prescribed_mean_zero_remainder_integral
#print axioms actual_prescribed_mean_zero_remainder_bound
end AdS4CFT3.DiskQES.Angular
