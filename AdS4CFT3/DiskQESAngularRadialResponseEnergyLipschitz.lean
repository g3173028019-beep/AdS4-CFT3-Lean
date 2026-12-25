import AdS4CFT3.DiskQESAngularRadialResponseEnergyDensity
import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds

/-!
# Actual exact nonlinear radial source-to-weighted-Hilbert stability
Integrating the exact squared weighted slope difference
on the actual physical disk yields
‖∇_p v_F−∇_p v_G‖² ≤ (8π/3) ε²‖F−G‖₂².
This is the physically normalized full-circle energy
difference, not the norm of a formal chart expansion.
It supplements the closed-chart uniform bound with
strong physical gradient stability for actual nonlinear
small-source solutions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_disk_radial_square_integrable : Integrable (fun x:ℝ×ℝ=>x.1^2) diskMeasure := by
  have I:IntervalIntegrable (fun t:ℝ=>t^2) volume 0 1:=(continuous_id.pow 2).continuousOn.intervalIntegrable
  have J:Integrable (fun t:ℝ=>t^2) RadialChartMeasure:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  exact J.comp_fst fullCircleVolume

theorem actual_disk_radial_square_integral :
    (∫x:ℝ×ℝ,x.1^2 ∂diskMeasure)=2*π/3 := by
  have I:Integrable (fun x:ℝ×ℝ=>x.1^2) (RadialChartMeasure.prod fullCircleVolume):=actual_disk_radial_square_integrable
  change (∫x:ℝ×ℝ,x.1^2 ∂RadialChartMeasure.prod fullCircleVolume)=_
  rw [integral_prod _ I]
  have E:(fun t:ℝ=>∫φ:ℝ,(t,φ).1^2 ∂fullCircleVolume)=fun t=>2*π*t^2:=by
    funext t
    change (∫_:ℝ,t^2 ∂fullCircleVolume)=_
    rw [integral_const,smul_eq_mul,full_circle_real_mass]
  rw [E,integral_const_mul]
  change 2*π*(∫t in Ioo (0:ℝ) 1,t^2)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num
  ring

theorem actual_radial_affine_energy_difference_sq {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2):
    ‖diskEnergyVector (radial_affine_graph_physical S)-
      diskEnergyVector (radial_affine_graph_physical T)‖^2≤
      (8*π/3)*(eps*radialAffineSourceNorm (F-G))^2 := by
  let h:=radialAffinePhysicalGraph eps F
  let g:=radialAffinePhysicalGraph eps G
  let H:=radial_affine_graph_physical S
  let G0:=radial_affine_graph_physical T
  let p:DiskGradientL2:=(physical_weighted_R_memLp H).toLp (physicalWeightedR h)
  let r:DiskGradientL2:=(physical_weighted_R_memLp G0).toLp (physicalWeightedR g)
  let q:DiskGradientL2:=(physical_weighted_A_memLp H).toLp (physicalWeightedA h)
  let s:DiskGradientL2:=(physical_weighted_A_memLp G0).toLp (physicalWeightedA g)
  have Q:physicalWeightedA h=fun _=>0:=by
    funext x
    unfold physicalWeightedA measuredGraphA
    rw [radial_affine_graph_angular,mul_zero]
  have S0:physicalWeightedA g=fun _=>0:=by
    funext x
    unfold physicalWeightedA measuredGraphA
    rw [radial_affine_graph_angular,mul_zero]
  have E:q-s=0:=by
    apply Lp.ext
    filter_upwards [(physical_weighted_A_memLp H).coeFn_toLp,(physical_weighted_A_memLp G0).coeFn_toLp,
      Lp.coeFn_sub q s,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x A0 B0 C0 D0
    change (q-s) x=(0:DiskGradientL2) x
    change (0:DiskGradientL2) x=0 at D0
    rw [D0]
    change q x=physicalWeightedA h x at A0
    change s x=physicalWeightedA g x at B0
    change (q-s) x=q x-s x at C0
    rw [C0,A0,B0,Q,S0,sub_zero]
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖p-r‖^2+‖q-s‖^2≤_
  rw [E,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,disk_L2_norm_sq_integral]
  have J:Integrable (fun x:ℝ×ℝ=>4*(eps*radialAffineSourceNorm (F-G))^2*x.1^2) diskMeasure:=
    actual_disk_radial_square_integrable.const_mul _
  have L:=integral_mono_ae (Lp.memLp (p-r)).integrable_sq J (by
    filter_upwards [(physical_weighted_R_memLp H).coeFn_toLp,
      (physical_weighted_R_memLp G0).coeFn_toLp,Lp.coeFn_sub p r,ae_actual_depth] with x A0 B0 C0 X
    change ((p-r) x)^2≤_
    change p x=physicalWeightedR h x at A0
    change r x=physicalWeightedR g x at B0
    change (p-r) x=p x-r x at C0
    rw [C0,A0,B0]
    exact actual_radial_graph_weighted_difference_energy_density S T A B X)
  rw [integral_const_mul,actual_disk_radial_square_integral] at L
  convert L using 1 <;>ring

theorem actual_radial_affine_energy_lipschitz {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2):
    ‖diskEnergyVector (radial_affine_graph_physical S)-
      diskEnergyVector (radial_affine_graph_physical T)‖≤sqrt (8*π/3)*eps*radialAffineSourceNorm (F-G) := by
  have N:=radial_affine_source_norm_nonneg (F-G)
  have E:=S.epsNonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0≤8*π/3)]
  exact (actual_radial_affine_energy_difference_sq S T A B).trans_eq (by ring)

#print axioms actual_disk_radial_square_integral
#print axioms actual_radial_affine_energy_lipschitz
end AdS4CFT3.DiskQES.Angular
