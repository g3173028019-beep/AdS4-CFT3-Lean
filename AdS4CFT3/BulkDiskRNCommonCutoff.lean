import AdS4CFT3.BulkDiskRNInvariantArea
import AdS4CFT3.BulkDiskRNLeadingEntropy

/-!
# Regulated charged disk and independent Schwarzschild/FG comparison

Take the difference of the two *bare* areas at identical physical
Schwarzschild depth Z=ε=Rs first. At sufficiently small metric
amplitude this difference tends, even before linearization, to
the continuously integrated regular kernel. The derivative of this
actual limiting Schwarzschild area matches the independent
Fefferman–Graham and Maxwell calculations.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.RN

def bare (m q R η s : ℝ) := ∫t in s..1,sqrt (indRoot m q R η t)/t^2
def primitiveRN (m q R t : ℝ) := m*R^3*(t^2/4-t^4/8)-q*R^4*(t^3/6-t^5/10)

theorem primitive_d (m q R t : ℝ) : HasDerivAt (primitiveRN m q R) (linearDensity m q R t) t := by
  have I:=hasDerivAt_id' t
  apply (((((I.fun_pow 2).div_const 4).fun_sub ((I.fun_pow 4).div_const 8)).const_mul (m*R^3)).fun_sub
    ((((I.fun_pow 3).div_const 6).fun_sub ((I.fun_pow 5).div_const 10)).const_mul (q*R^4))).congr_deriv
  unfold linearDensity profile; ring

theorem radial_area_readout (m q R : ℝ) :
    (∫t in (0:ℝ)..1,linearDensity m q R t)=m*R^3/8-q*R^4/15 := by
  have C : Continuous (linearDensity m q R) := by unfold linearDensity profile; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_d m q R t) (C.intervalIntegrable _ _)]
  unfold primitiveRN; norm_num; ring

theorem finite_cut_subtraction {s m q R η : ℝ} (S : s∈Ioo (0:ℝ) 1)
    (F : ∀t∈Icc (0:ℝ) 1,1/2<blackening m q R η t) :
    bare m q R η s-bare m q R 0 s=η*∫t in s..1,regularKernel m q R η t := by
  have I (a : ℝ) (W:∀t∈Icc s 1,0<blackening m q R a t) :
      IntervalIntegrable (fun t:ℝ=>sqrt (indRoot m q R a t)/t^2) volume s 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le S.2.le]
    intro t T
    have P:=S.1.trans_le T.1
    have B : ContinuousAt (blackening m q R a) t := by unfold blackening perturb; fun_prop
    have H : ContinuousAt (indRoot m q R a) t := by
      exact (continuousAt_id.pow 2).add ((continuousAt_const.sub (continuousAt_id.pow 2)).div B (W t T).ne')
    exact (H.sqrt.div (continuousAt_id.pow 2) (pow_ne_zero 2 P.ne')).continuousWithinAt
  have E : ∀t∈Icc s 1,0<blackening m q R η t := fun t T=>lt_trans (by norm_num) (F t ⟨S.1.le.trans T.1,T.2⟩)
  unfold bare
  rw [←intervalIntegral.integral_sub (I η E) (I 0 (by simp [blackening])),←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo; intro t H; rw [uIoo_of_le S.2.le] at H
  have T : t∈Ioo (0:ℝ) 1:=⟨S.1.trans H.1,H.2⟩
  dsimp only
  rw [←true_raw_area T (F t (Ioo_subset_Icc_self T))]
  simp only [rawArea,indRoot,blackening,zero_mul,add_zero,div_one,add_sub_cancel,sqrt_one]; ring

theorem physical_removed {m q R η : ℝ} (F : ∀t∈Icc (0:ℝ) 1,1/2<blackening m q R η t) :
    Tendsto (fun s=>bare m q R η s-bare m q R 0 s) (𝓝[>] (0:ℝ)) (𝓝 (actualArea m q R η)) := by
  have pair : Continuous (fun t:ℝ=>(η,t)):=continuous_const.prodMk continuous_id
  have C:= (kernel_joint m q R).comp pair
  change Continuous (fun t:ℝ=>regularKernel m q R η t) at C
  have D:=intervalIntegral.continuous_primitive (μ:=volume) C.intervalIntegrable 1
  have H:=((D.neg.const_mul η).continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have V : actualArea m q R η=η*-(∫t in (1:ℝ)..0,regularKernel m q R η t) := by
    unfold actualArea; rw [←intervalIntegral.integral_symm (1:ℝ) 0,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    exact true_raw_area T (F t (Ioo_subset_Icc_self T))
  rw [V]; apply H.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s S
  change η*(-(∫t in (1:ℝ)..s,regularKernel m q R η t))=bare m q R η s-bare m q R 0 s
  rw [finite_cut_subtraction S F,←intervalIntegral.integral_symm (1:ℝ) s]

theorem physical_electric_deficit {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R) (m e : ℝ) :
    HasDerivAt (fun η:ℝ=>η*boundaryModular R (CFTDensity L G (m/3))-
      (2*π*L^2/(4*G))*actualArea m (electricQ L G g2 e) R η)
      (Maxwell.boostEnergy L g2 R (staticMode e)) 0 := by
  let q:=electricQ L G g2 e
  have V:=actual_metric_derivative m q R; rw [radial_area_readout] at V
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (boundaryModular R (CFTDensity L G (m/3)))).fun_sub
    (V.const_mul (2*π*L^2/(4*G)))).congr_deriv
  rw [boundary_value rp,Maxwell.integrated_energy LP g rp]
  unfold CFTDensity Maxwell.response staticMode Maxwell.energySquare q electricQ; dsimp
  field_simp [pi_ne_zero,LP.ne',GP.ne',g.ne'] <;> ring

#print axioms physical_removed
#print axioms physical_electric_deficit
end AdS4CFT3.BulkDiskModular.RN
