import AdS4CFT3.HydroElectricRNShearPhysicalDispersion
/-!
# Restoring the horizon scale in the measured shear spectrum

In 2+1 boundary dimensions the signed shear susceptibility has weight
three, but its dissipative density divided by frequency has weight two.
The integrated spectral area must therefore scale like ε, whereas its
oscillatory 1/Ω² tail is controlled by charge density squared.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def dimensionalResponse (h q:ℝ) (hot:q^2<3) (s:ℂ):ℂ:=(h:ℂ)^3*vacuumSubtracted hot (s/(h:ℂ))
def dimensionalWeight (h q:ℝ) (hot:q^2<3) (Ω:ℝ):ℝ:=h^2*spectralWeight hot (Ω/h)

theorem dimensionful_flux {h q Ω:ℝ} (hp:0<h) (hot:q^2<3) (wp:0<Ω):
    (dimensionalResponse h q hot (edge Ω)).im/Ω=dimensionalWeight h q hot Ω:=by
  have p:=div_pos wp hp
  have v:edge Ω/(h:ℂ)=edge (Ω/h):=by unfold edge;push_cast;ring
  unfold dimensionalResponse dimensionalWeight;rw [v,physical_spectral_weight hot p,←Complex.ofReal_pow,Complex.im_ofReal_mul]
  field_simp [hp.ne',wp.ne'] <;>ring

theorem dimensional_dc {h q:ℝ} (hp:0<h) (hot:q^2<3):
    Continuous (dimensionalWeight h q hot) ∧ dimensionalWeight h q hot 0=h^2:=by
  refine ⟨continuous_const.mul ((weight_continuous hot).comp (continuous_id.div_const h)),?_⟩
  simp [dimensionalWeight,spectralWeight]

theorem dimensionful_budget {h q:ℝ} (hp:0<h) (hot:q^2<3):
    IntegrableOn (dimensionalWeight h q hot) (Ioi 0) ∧
    (∫Ω in Ioi (0:ℝ),dimensionalWeight h q hot Ω)=3*Real.pi*physicalEnergy h q/16:=by
  have M:=physical_shear_sum (sq_nonneg q) hot
  have I:IntegrableOn (fun Ω:ℝ=>h^2*spectralWeight hot (h⁻¹*Ω)) (Ioi 0):=((integrableOn_Ioi_comp_mul_left_iff (spectralWeight hot) 0 (inv_pos.mpr hp)).mpr (by simpa using M.1)).const_mul (h^2)
  have scale (Ω:ℝ):dimensionalWeight h q hot Ω=h^2*spectralWeight hot (h⁻¹*Ω):=by
    unfold dimensionalWeight;rw [div_eq_inv_mul]
  refine ⟨I.congr_fun (fun Ω _=>(scale Ω).symm) measurableSet_Ioi,?_⟩
  simp_rw [scale];rw [integral_const_mul,integral_comp_mul_left_Ioi _ 0 (inv_pos.mpr hp),inv_inv,mul_zero,M.2,smul_eq_mul]
  unfold physicalEnergy;ring

theorem dimensionful_charge_tail {h q:ℝ} (hp:0<h) (hot:q^2<3):
    Tendsto (fun Ω:ℝ=>Ω^2*dimensionalWeight h q hot Ω) atTop (𝓝 ((physicalDensity h q)^2/4)):=by
  have s:Tendsto (fun Ω:ℝ=>Ω/h) atTop atTop:=by
    simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have t:=((spectral_signed_charge (sq_nonneg q) hot).comp s).const_mul (h^4)
  rw [show h^4*q^2=(physicalDensity h q)^2/4 by unfold physicalDensity;ring] at t
  apply t.congr';filter_upwards with Ω
  change h^4*((Ω/h)^2*spectralWeight hot (Ω/h))=Ω^2*dimensionalWeight h q hot Ω
  unfold dimensionalWeight;field_simp [hp.ne'] <;>ring

theorem dimensionful_dispersion {h q K:ℝ} (hp:0<h) (hot:q^2<3) (kp:0<K):
    (2/Real.pi)*(∫Ω in Ioi (0:ℝ),abelKernel K Ω*dimensionalWeight h q hot Ω)=physicalAction h q K:=by
  have pos:=div_pos kp hp
  have H:=abel_value (sq_nonneg q) hot pos (measured_once_subtracted (sq_nonneg q) hot)
  let g:=fun ω:ℝ=>abelKernel (K/h) ω*spectralWeight hot ω
  have same (Ω:ℝ):abelKernel K Ω*dimensionalWeight h q hot Ω=h^2*g (h⁻¹*Ω):=by
    have e:abelKernel K Ω=abelKernel (K/h) (h⁻¹*Ω):=by
      have d:K^2+Ω^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos kp) (sq_nonneg Ω)).ne'
      have m:(K/h)^2+(h⁻¹*Ω)^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos pos) (sq_nonneg _)).ne'
      unfold abelKernel;field_simp [hp.ne',d,m] <;>ring
    unfold dimensionalWeight g;rw [e,div_eq_inv_mul Ω];ring
  simp_rw [same];rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hp),inv_inv,mul_zero,smul_eq_mul]
  unfold physicalAction;rw [←H];unfold abelIntegral g;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
