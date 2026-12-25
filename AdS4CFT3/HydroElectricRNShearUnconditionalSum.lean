import AdS4CFT3.HydroElectricRNShearContourViscosity
/-!
# Unconditional planar RN shear sum rule

The ordinary one-sided thermal-minus-vacuum integral is derived from the
actual causal response, not passed in as a spectral or KMS input. The
potentially signed integrand is absolutely integrable. Normalization:
R=L=16πG=g²=1, T=(3−a)/(4π), energy density ε=2(1+a).
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Planar.Hydro.Spectral

theorem zero_kernel_edge {a ω:ℝ} (hot:a<3) (wp:0<ω):
    (zeroKernel hot (Rectangle.point 0 ω)).re=spectralWeight hot ω-uvCoefficient a*(1+ω^2)⁻¹:=by
  have n:edge ω≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr wp.ne') Complex.I_ne_zero
  have e:Rectangle.point 0 ω=edge ω:=by simp [Rectangle.point,edge]
  rw [e,zeroKernel,viscosityAmplitude,if_neg n,Complex.sub_re,physical_spectral_weight hot wp]
  have h:(vacuumSubtracted hot (edge ω)/edge ω).re=(vacuumSubtracted hot (edge ω)).im/ω:=by
    simp [edge,Complex.div_re,Complex.normSq_apply];field_simp [wp.ne'] <;>ring
  rw [h];congr 1
  simp [edge,Complex.div_re,Complex.normSq_apply,div_eq_mul_inv,pow_two]

theorem physical_shear_sum {a:ℝ} (an:0≤a) (hot:a<3):
    IntegrableOn (spectralWeight hot) (Ioi 0) ∧
    (∫ω in Ioi (0:ℝ),spectralWeight hot ω)=3*Real.pi*DC.energy a/16:=by
  obtain ⟨C,cn,B,tail⟩:=zero_tail an hot
  obtain ⟨co,di,real⟩:=zero_geometry an hot
  obtain ⟨I,Z⟩:=Quarter.vanishing cn tail co di real
  let A:=uvCoefficient a
  let q:=fun ω:ℝ=>(zeroKernel hot (Rectangle.point 0 ω)).re
  let l:=fun ω:ℝ=>A*(1+ω^2)⁻¹
  have qi:IntegrableOn q (Ioi 0):=I.re
  have li:IntegrableOn l (Ioi 0):=(integrable_inv_one_add_sq.const_mul A).integrableOn
  have qz:(∫ω in Ioi (0:ℝ),q ω)=0:=(show _=(∫ω in Ioi (0:ℝ),zeroKernel hot (Rectangle.point 0 ω)).re from integral_re I).trans Z
  have eq:EqOn (fun ω=>q ω+l ω) (spectralWeight hot) (Ioi 0):=by
    intro ω hp;dsimp only [q,l,A];rw [zero_kernel_edge hot hp];ring
  refine ⟨(qi.add li).congr_fun eq measurableSet_Ioi,?_⟩
  rw [←setIntegral_congr_fun measurableSet_Ioi eq,integral_add qi li,qz,zero_add]
  unfold l A;rw [integral_const_mul,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]
  unfold uvCoefficient DC.energy;ring

theorem spectral_signed_charge {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (fun ω:ℝ=>ω^2*spectralWeight hot ω) atTop (𝓝 a):=by
  obtain ⟨C,cn,B,_,H⟩:=Darboux.real_frequency_tail an hot
  have rate:Tendsto (fun ω:ℝ=>C/ω^2) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,←inv_pow,zero_pow (by decide : 2≠0),mul_zero] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2 |>.const_mul C
  rw [Metric.tendsto_nhds];intro ε ep
  filter_upwards [eventually_gt_atTop B,eventually_gt_atTop (0:ℝ),rate.eventually_lt_const ep] with ω h wp small
  rw [Real.dist_eq]
  calc |ω^2*spectralWeight hot ω-a|=ω^2*|spectralWeight hot ω-a/ω^2|:=by
         rw [←abs_of_nonneg (sq_nonneg ω),←abs_mul];congr 1;rw [abs_of_nonneg (sq_nonneg ω)];field_simp [wp.ne'] <;>ring
       _≤ω^2*(C/ω^4):=mul_le_mul_of_nonneg_left (H ω h) (sq_nonneg _)
       _<ε:=by convert small using 1 <;>field_simp [wp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
